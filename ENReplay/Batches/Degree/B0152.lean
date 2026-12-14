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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09600
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-65713) 8388608, degreeTerms% "02642 1;02648 -1;06371 -1;10370 -1;07758 -1;11092 -1;09714 -1;13528 -1;10538 -1;13903 -1;12550 -1;14662 -1;12888 -1;14789 -1;12967 -1;14863 -1;13730 -1;15077 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02648 B09600.97;06371 B09600.122;07758 B09600.116;09714 B09600.123;10538 B09600.117;12550 B09600.124;12888 B09600.120;12967 B09600.125;13730 B09600.121;10370 B09600.102;11092 B09600.103;13528 B09600.104;13903 B09600.105;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B09600.113"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (4321) 2097152, degreeTerms% "02642 1;02652 -1;05653 -1;10000 -1;07656 -1;13071 -1;09714 -1;13528 -1;10538 -1;13903 -1;07837 -1;11220 -1;10636 -1;13994 -1;12967 -1;14863 -1;13730 -1;15077 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02652 B09600.97;05653 B09600.126;07656 B09600.115;09714 B09600.123;10538 B09600.117;07837 B09600.127;10636 B09600.119;12967 B09600.125;13730 B09600.121;10000 B09600.100;13071 B09600.101;13528 B09600.104;13903 B09600.105;11220 B09600.108;13994 B09600.109;14863 B09600.112;15077 B09600.113"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-38731) 67108864, degreeTerms% "02642 1;02645 -1;06252 -1;10298 -1;09626 -1;13501 -1;12550 -1;14662 -1;12888 -1;14789 -1;07837 -1;11220 -1;10636 -1;13994 -1;12967 -1;14863 -1;13730 -1;15077 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02645 B09600.97;06252 B09600.128;09626 B09600.118;07837 B09600.127;10636 B09600.119;12550 B09600.124;12888 B09600.120;12967 B09600.125;13730 B09600.121;10298 B09600.106;13501 B09600.107;11220 B09600.108;13994 B09600.109;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B09600.113"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-54767) 4194304, degreeTerms% "08253 1;08259 -1;17683 -1;19058 -1;19106 -1;20827 -1;19068 -1;26032 -1;26179 -1;30328 -1;19110 -1;26165 -1;26289 -1;30524 -1;20836 -1;30338 -1;30547 -1;36833 -1;32059 -1;32213 -1;32616 -1;33164 -1;32248 -1;37022 -1;37070 -1;37181 -1;32604 -1;37075 -1;37238 -1;37370 -1;33210 -1;37188 -1;37377 -1;37481 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08259 B09600.129;17683 B09600.130;19058 B09600.131;19106 B09600.132;20827 B09600.133;19068 B09600.134;26032 B09600.135;26179 B09600.136;30328 B09600.137;19110 B09600.138;26165 B09600.139;26289 B09600.140;30524 B09600.141;20836 B09600.142;30338 B09600.143;30547 B09600.144;36833 B09600.145;32059 B09600.146;32213 B09600.147;32616 B09600.148;33164 B09600.149;32248 B09600.150;37022 B09600.151;37070 B09600.152;37181 B09600.153;32604 B09600.154;37075 B09600.155;37238 B09600.156;37370 B09600.157;33210 B09600.158;37188 B09600.159;37377 B09600.160;37481 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-160981) 67108864, degreeTerms% "08253 1;08258 -1;18085 -1;19058 -1;20035 -1;20827 -1;24655 -1;26032 -1;28138 -1;30328 -1;25741 -1;26165 -1;30420 -1;30524 -1;28172 -1;30338 -1;36787 -1;36833 -1;27613 -1;32213 -1;29702 -1;33164 -1;34911 -1;37022 -1;37099 -1;37181 -1;37047 -1;37075 -1;37292 -1;37370 -1;37123 -1;37188 -1;37426 -1;37481 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08258 B09600.129;18085 B09600.162;19058 B09600.131;20035 B09600.163;20827 B09600.133;24655 B09600.164;26032 B09600.135;28138 B09600.165;30328 B09600.137;25741 B09600.166;26165 B09600.139;30420 B09600.167;30524 B09600.141;28172 B09600.168;30338 B09600.143;36787 B09600.169;36833 B09600.145;27613 B09600.170;32213 B09600.147;29702 B09600.171;33164 B09600.149;34911 B09600.172;37022 B09600.151;37099 B09600.173;37181 B09600.153;37047 B09600.207;37075 B09600.155;37292 B09600.175;37370 B09600.157;37123 B09600.176;37188 B09600.159;37426 B09600.177;37481 B09600.161"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4749801) 67108864, degreeTerms% "08253 1;08257 -1;18456 -1;19106 -1;20035 -1;20827 -1;25754 -1;26179 -1;28138 -1;30328 -1;25844 -1;26289 -1;30420 -1;30524 -1;30430 -1;30547 -1;36787 -1;36833 -1;28459 -1;32616 -1;29702 -1;33164 -1;37039 -1;37070 -1;37099 -1;37181 -1;37213 -1;37238 -1;37292 -1;37370 -1;37299 -1;37377 -1;37426 -1;37481 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08257 B09600.129;18456 B09600.178;19106 B09600.132;20035 B09600.163;20827 B09600.133;25754 B09600.179;26179 B09600.136;28138 B09600.165;30328 B09600.137;25844 B09600.180;26289 B09600.140;30420 B09600.167;30524 B09600.141;30430 B09600.181;30547 B09600.144;36787 B09600.169;36833 B09600.145;28459 B09600.182;32616 B09600.148;29702 B09600.171;33164 B09600.149;37039 B09600.183;37070 B09600.152;37099 B09600.173;37181 B09600.153;37213 B09600.184;37238 B09600.156;37292 B09600.175;37370 B09600.157;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1379135) 33554432, degreeTerms% "08253 1;08256 -1;18111 -1;19068 -1;24655 -1;26032 -1;25754 -1;26179 -1;28138 -1;30328 -1;20055 -1;20836 -1;28172 -1;30338 -1;30430 -1;30547 -1;36787 -1;36833 -1;27630 -1;32248 -1;34911 -1;37022 -1;37039 -1;37070 -1;37099 -1;37181 -1;29742 -1;33210 -1;37123 -1;37188 -1;37299 -1;37377 -1;37426 -1;37481 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08256 B09600.129;18111 B09600.186;19068 B09600.134;24655 B09600.164;26032 B09600.135;25754 B09600.179;26179 B09600.136;28138 B09600.165;30328 B09600.137;20055 B09600.187;20836 B09600.142;28172 B09600.168;30338 B09600.143;30430 B09600.181;30547 B09600.144;36787 B09600.169;36833 B09600.145;27630 B09600.188;32248 B09600.150;34911 B09600.172;37022 B09600.151;37039 B09600.183;37070 B09600.152;37099 B09600.173;37181 B09600.153;29742 B09600.189;33210 B09600.158;37123 B09600.176;37188 B09600.159;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4103339) 67108864, degreeTerms% "08253 1;08255 -1;18435 -1;19110 -1;25741 -1;26165 -1;25844 -1;26289 -1;30420 -1;30524 -1;20055 -1;20836 -1;28172 -1;30338 -1;30430 -1;30547 -1;36787 -1;36833 -1;28441 -1;32604 -1;37047 -1;37075 -1;37213 -1;37238 -1;37292 -1;37370 -1;29742 -1;33210 -1;37123 -1;37188 -1;37299 -1;37377 -1;37426 -1;37481 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08255 B09600.129;18435 B09600.190;19110 B09600.138;25741 B09600.166;26165 B09600.139;25844 B09600.180;26289 B09600.140;30420 B09600.167;30524 B09600.141;20055 B09600.187;20836 B09600.142;28172 B09600.168;30338 B09600.143;30430 B09600.181;30547 B09600.144;36787 B09600.169;36833 B09600.145;28441 B09600.191;32604 B09600.154;37047 B09600.207;37075 B09600.155;37213 B09600.184;37238 B09600.156;37292 B09600.175;37370 B09600.157;29742 B09600.189;33210 B09600.158;37123 B09600.176;37188 B09600.159;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1661891) 67108864, degreeTerms% "08253 1;08254 -1;25974 -1;32059 -1;27613 -1;32213 -1;28459 -1;32616 -1;29702 -1;33164 -1;27630 -1;32248 -1;34911 -1;37022 -1;37039 -1;37070 -1;37099 -1;37181 -1;28441 -1;32604 -1;37047 -1;37075 -1;37213 -1;37238 -1;37292 -1;37370 -1;29742 -1;33210 -1;37123 -1;37188 -1;37299 -1;37377 -1;37426 -1;37481 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08254 B09600.129;25974 B09600.192;32059 B09600.146;27613 B09600.170;32213 B09600.147;28459 B09600.182;32616 B09600.148;29702 B09600.171;33164 B09600.149;27630 B09600.188;32248 B09600.150;34911 B09600.172;37022 B09600.151;37039 B09600.183;37070 B09600.152;37099 B09600.173;37181 B09600.153;28441 B09600.191;32604 B09600.154;37047 B09600.207;37075 B09600.155;37213 B09600.184;37238 B09600.156;37292 B09600.175;37370 B09600.157;29742 B09600.189;33210 B09600.158;37123 B09600.176;37188 B09600.159;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-107415) 16777216, degreeTerms% "02676 1;02677 -1;08266 -1;09846 -1;10291 -1;11099 -1;09923 -1;13078 -1;13487 -1;13909 -1;10397 -1;13587 -1;14673 -1;14807 -1;11193 -1;13960 -1;14853 -1;15089 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02677 B09600.97;08266 B09600.208;09923 B09600.99;09846 B09600.100;13078 B09600.209;10397 B09600.193;11193 B09600.103;13587 B09600.104;13960 B09600.105;10291 B09600.203;13487 B09600.107;11099 B09600.108;13909 B09600.109;14673 B09600.210;14853 B09600.111;14807 B09600.196;15089 B09600.113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-801047) 67108864, degreeTerms% "02676 1;02686 -1;05597 -1;09846 -1;07764 -1;11099 -1;07667 -1;13078 -1;10587 -1;13909 -1;09694 -1;13587 -1;12936 -1;14807 -1;10559 -1;13960 -1;13742 -1;15089 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02686 B09600.97;05597 B09600.126;07667 B09600.115;09694 B09600.198;10559 B09600.117;07764 B09600.127;10587 B09600.119;12936 B09600.125;13742 B09600.121;09846 B09600.100;13078 B09600.209;13587 B09600.104;13960 B09600.105;11099 B09600.108;13909 B09600.109;14807 B09600.196;15089 B09600.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (293781) 33554432, degreeTerms% "02676 1;02679 -1;06238 -1;10291 -1;07764 -1;11099 -1;09661 -1;13487 -1;10587 -1;13909 -1;12560 -1;14673 -1;12936 -1;14807 -1;12902 -1;14853 -1;13742 -1;15089 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02679 B09600.97;06238 B09600.128;09661 B09600.118;07764 B09600.127;10587 B09600.119;12560 B09600.124;12902 B09600.120;12936 B09600.125;13742 B09600.121;10291 B09600.203;13487 B09600.107;11099 B09600.108;13909 B09600.109;14673 B09600.210;14853 B09600.111;14807 B09600.196;15089 B09600.113"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-173597) 67108864, degreeTerms% "02676 1;02691 -1;05569 -1;09923 -1;07667 -1;13078 -1;09661 -1;13487 -1;10587 -1;13909 -1;07818 -1;11193 -1;10559 -1;13960 -1;12902 -1;14853 -1;13742 -1;15089 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02691 B09600.97;05569 B09600.114;07667 B09600.115;07818 B09600.116;10559 B09600.117;09661 B09600.118;10587 B09600.119;12902 B09600.120;13742 B09600.121;09923 B09600.99;13078 B09600.209;11193 B09600.103;13960 B09600.105;13487 B09600.107;13909 B09600.109;14853 B09600.111;15089 B09600.113"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4411459) 67108864, degreeTerms% "02676 1;02682 -1;06392 -1;10397 -1;09694 -1;13587 -1;12560 -1;14673 -1;12936 -1;14807 -1;07818 -1;11193 -1;10559 -1;13960 -1;12902 -1;14853 -1;13742 -1;15089 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02682 B09600.97;06392 B09600.122;07818 B09600.116;09694 B09600.198;10559 B09600.117;12560 B09600.124;12902 B09600.120;12936 B09600.125;13742 B09600.121;10397 B09600.193;11193 B09600.103;13587 B09600.104;13960 B09600.105;14673 B09600.210;14853 B09600.111;14807 B09600.196;15089 B09600.113"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-393827) 33554432, degreeTerms% "08260 1;08266 -1;17684 -1;19060 -1;19102 -1;20828 -1;19066 -1;26034 -1;26174 -1;30329 -1;19114 -1;26170 -1;26287 -1;30528 -1;20835 -1;30337 -1;30543 -1;36834 -1;32060 -1;32214 -1;32599 -1;33166 -1;32242 -1;37023 -1;37067 -1;37182 -1;32630 -1;37078 -1;37237 -1;37371 -1;33197 -1;37187 -1;37376 -1;37482 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08266 B09600.129;17684 B09600.130;19060 B09600.131;19102 B09600.132;20828 B09600.133;19066 B09600.134;26034 B09600.135;26174 B09600.136;30329 B09600.137;19114 B09600.138;26170 B09600.139;26287 B09600.140;30528 B09600.141;20835 B09600.142;30337 B09600.143;30543 B09600.144;36834 B09600.145;32060 B09600.146;32214 B09600.147;32599 B09600.148;33166 B09600.149;32242 B09600.150;37023 B09600.151;37067 B09600.152;37182 B09600.153;32630 B09600.154;37078 B09600.155;37237 B09600.156;37371 B09600.157;33197 B09600.158;37187 B09600.159;37376 B09600.160;37482 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4807905) 67108864, degreeTerms% "08260 1;08265 -1;18089 -1;19060 -1;20036 -1;20828 -1;24658 -1;26034 -1;28139 -1;30329 -1;25746 -1;26170 -1;30423 -1;30528 -1;28166 -1;30337 -1;36788 -1;36834 -1;27614 -1;32214 -1;29704 -1;33166 -1;34913 -1;37023 -1;37101 -1;37182 -1;37050 -1;37078 -1;37293 -1;37371 -1;37119 -1;37187 -1;37427 -1;37482 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08265 B09600.129;18089 B09600.162;19060 B09600.131;20036 B09600.163;20828 B09600.133;24658 B09600.164;26034 B09600.135;28139 B09600.165;30329 B09600.137;25746 B09600.166;26170 B09600.139;30423 B09600.167;30528 B09600.141;28166 B09600.168;30337 B09600.143;36788 B09600.169;36834 B09600.145;27614 B09600.170;32214 B09600.147;29704 B09600.171;33166 B09600.149;34913 B09600.211;37023 B09600.151;37101 B09600.173;37182 B09600.153;37050 B09600.174;37078 B09600.155;37293 B09600.175;37371 B09600.157;37119 B09600.200;37187 B09600.159;37427 B09600.177;37482 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2901591) 67108864, degreeTerms% "08260 1;08264 -1;18434 -1;19102 -1;20036 -1;20828 -1;25749 -1;26174 -1;28139 -1;30329 -1;25842 -1;26287 -1;30423 -1;30528 -1;30427 -1;30543 -1;36788 -1;36834 -1;28436 -1;32599 -1;29704 -1;33166 -1;37041 -1;37067 -1;37101 -1;37182 -1;37212 -1;37237 -1;37293 -1;37371 -1;37298 -1;37376 -1;37427 -1;37482 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08264 B09600.129;18434 B09600.178;19102 B09600.132;20036 B09600.163;20828 B09600.133;25749 B09600.179;26174 B09600.136;28139 B09600.165;30329 B09600.137;25842 B09600.180;26287 B09600.140;30423 B09600.167;30528 B09600.141;30427 B09600.181;30543 B09600.144;36788 B09600.169;36834 B09600.145;28436 B09600.182;32599 B09600.148;29704 B09600.171;33166 B09600.149;37041 B09600.183;37067 B09600.152;37101 B09600.173;37182 B09600.153;37212 B09600.184;37237 B09600.156;37293 B09600.175;37371 B09600.157;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1089259) 33554432, degreeTerms% "08260 1;08263 -1;18100 -1;19066 -1;24658 -1;26034 -1;25749 -1;26174 -1;28139 -1;30329 -1;20051 -1;20835 -1;28166 -1;30337 -1;30427 -1;30543 -1;36788 -1;36834 -1;27625 -1;32242 -1;34913 -1;37023 -1;37041 -1;37067 -1;37101 -1;37182 -1;29731 -1;33197 -1;37119 -1;37187 -1;37298 -1;37376 -1;37427 -1;37482 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08263 B09600.129;18100 B09600.186;19066 B09600.134;24658 B09600.164;26034 B09600.135;25749 B09600.179;26174 B09600.136;28139 B09600.165;30329 B09600.137;20051 B09600.187;20835 B09600.142;28166 B09600.168;30337 B09600.143;30427 B09600.181;30543 B09600.144;36788 B09600.169;36834 B09600.145;27625 B09600.202;32242 B09600.150;34913 B09600.211;37023 B09600.151;37041 B09600.183;37067 B09600.152;37101 B09600.173;37182 B09600.153;29731 B09600.189;33197 B09600.158;37119 B09600.200;37187 B09600.159;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (263617) 16777216, degreeTerms% "08260 1;08262 -1;18460 -1;19114 -1;25746 -1;26170 -1;25842 -1;26287 -1;30423 -1;30528 -1;20051 -1;20835 -1;28166 -1;30337 -1;30427 -1;30543 -1;36788 -1;36834 -1;28471 -1;32630 -1;37050 -1;37078 -1;37212 -1;37237 -1;37293 -1;37371 -1;29731 -1;33197 -1;37119 -1;37187 -1;37298 -1;37376 -1;37427 -1;37482 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08262 B09600.129;18460 B09600.190;19114 B09600.138;25746 B09600.166;26170 B09600.139;25842 B09600.180;26287 B09600.140;30423 B09600.167;30528 B09600.141;20051 B09600.187;20835 B09600.142;28166 B09600.168;30337 B09600.143;30427 B09600.181;30543 B09600.144;36788 B09600.169;36834 B09600.145;28471 B09600.191;32630 B09600.154;37050 B09600.174;37078 B09600.155;37212 B09600.184;37237 B09600.156;37293 B09600.175;37371 B09600.157;29731 B09600.189;33197 B09600.158;37119 B09600.200;37187 B09600.159;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8591051) 67108864, degreeTerms% "08260 1;08261 -1;25976 -1;32060 -1;27614 -1;32214 -1;28436 -1;32599 -1;29704 -1;33166 -1;27625 -1;32242 -1;34913 -1;37023 -1;37041 -1;37067 -1;37101 -1;37182 -1;28471 -1;32630 -1;37050 -1;37078 -1;37212 -1;37237 -1;37293 -1;37371 -1;29731 -1;33197 -1;37119 -1;37187 -1;37298 -1;37376 -1;37427 -1;37482 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08261 B09600.129;25976 B09600.212;32060 B09600.146;27614 B09600.170;32214 B09600.147;28436 B09600.182;32599 B09600.148;29704 B09600.171;33166 B09600.149;27625 B09600.202;32242 B09600.150;34913 B09600.211;37023 B09600.151;37041 B09600.183;37067 B09600.152;37101 B09600.173;37182 B09600.153;28471 B09600.191;32630 B09600.154;37050 B09600.174;37078 B09600.155;37212 B09600.184;37237 B09600.156;37293 B09600.175;37371 B09600.157;29731 B09600.189;33197 B09600.158;37119 B09600.200;37187 B09600.159;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3238797) 67108864, degreeTerms% "02752 1;02753 -1;08273 -1;09853 -1;10324 -1;11105 -1;10007 -1;13085 -1;13540 -1;13916 -1;10331 -1;13581 -1;14669 -1;14814 -1;11240 -1;14020 -1;14877 -1;15115 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02753 B09600.97;08273 B09600.98;09853 B09600.99;10007 B09600.100;13085 B09600.101;10324 B09600.193;11105 B09600.103;13540 B09600.104;13916 B09600.105;10331 B09600.106;13581 B09600.107;11240 B09600.108;14020 B09600.109;14669 B09600.213;14814 B09600.111;14877 B09600.112;15115 B09600.113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3423373) 67108864, degreeTerms% "02752 1;02767 -1;05611 -1;09853 -1;07771 -1;11105 -1;07702 -1;13085 -1;10615 -1;13916 -1;09680 -1;13581 -1;12948 -1;14814 -1;10699 -1;14020 -1;13796 -1;15115 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02767 B09600.97;05611 B09600.114;07702 B09600.115;07771 B09600.116;10615 B09600.117;09680 B09600.118;10699 B09600.119;12948 B09600.120;13796 B09600.121;09853 B09600.99;13085 B09600.101;11105 B09600.103;13916 B09600.105;13581 B09600.107;14020 B09600.109;14814 B09600.111;15115 B09600.113"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2919611) 67108864, degreeTerms% "02752 1;02758 -1;06280 -1;10324 -1;07771 -1;11105 -1;09727 -1;13540 -1;10615 -1;13916 -1;12540 -1;14669 -1;12948 -1;14814 -1;12992 -1;14877 -1;13796 -1;15115 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02758 B09600.97;06280 B09600.122;07771 B09600.116;09727 B09600.198;10615 B09600.117;12540 B09600.214;12948 B09600.120;12992 B09600.125;13796 B09600.121;10324 B09600.193;11105 B09600.103;13540 B09600.104;13916 B09600.105;14669 B09600.213;14814 B09600.111;14877 B09600.112;15115 B09600.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1759719) 33554432, degreeTerms% "02752 1;02762 -1;05674 -1;10007 -1;07702 -1;13085 -1;09727 -1;13540 -1;10615 -1;13916 -1;07857 -1;11240 -1;10699 -1;14020 -1;12992 -1;14877 -1;13796 -1;15115 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02762 B09600.97;05674 B09600.126;07702 B09600.115;09727 B09600.198;10615 B09600.117;07857 B09600.127;10699 B09600.119;12992 B09600.125;13796 B09600.121;10007 B09600.100;13085 B09600.101;13540 B09600.104;13916 B09600.105;11240 B09600.108;14020 B09600.109;14877 B09600.112;15115 B09600.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5677513) 67108864, degreeTerms% "02752 1;02755 -1;06294 -1;10331 -1;09680 -1;13581 -1;12540 -1;14669 -1;12948 -1;14814 -1;07857 -1;11240 -1;10699 -1;14020 -1;12992 -1;14877 -1;13796 -1;15115 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02755 B09600.97;06294 B09600.128;09680 B09600.118;07857 B09600.127;10699 B09600.119;12540 B09600.214;12948 B09600.120;12992 B09600.125;13796 B09600.121;10331 B09600.106;13581 B09600.107;11240 B09600.108;14020 B09600.109;14669 B09600.213;14814 B09600.111;14877 B09600.112;15115 B09600.113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (42237) 8388608, degreeTerms% "08267 1;08273 -1;17685 -1;19061 -1;19103 -1;20829 -1;19069 -1;26036 -1;26175 -1;30330 -1;19111 -1;26166 -1;26286 -1;30527 -1;20838 -1;30340 -1;30546 -1;36835 -1;32061 -1;32215 -1;32607 -1;33167 -1;32253 -1;37024 -1;37068 -1;37183 -1;32612 -1;37076 -1;37236 -1;37372 -1;33215 -1;37189 -1;37378 -1;37483 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08273 B09600.129;17685 B09600.130;19061 B09600.131;19103 B09600.132;20829 B09600.133;19069 B09600.134;26036 B09600.135;26175 B09600.136;30330 B09600.137;19111 B09600.138;26166 B09600.139;26286 B09600.140;30527 B09600.141;20838 B09600.142;30340 B09600.143;30546 B09600.144;36835 B09600.145;32061 B09600.146;32215 B09600.147;32607 B09600.148;33167 B09600.149;32253 B09600.150;37024 B09600.151;37068 B09600.152;37183 B09600.153;32612 B09600.154;37076 B09600.155;37236 B09600.156;37372 B09600.157;33215 B09600.158;37189 B09600.159;37378 B09600.160;37483 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-68103) 8388608, degreeTerms% "08267 1;08272 -1;18090 -1;19061 -1;20037 -1;20829 -1;24661 -1;26036 -1;28141 -1;30330 -1;25742 -1;26166 -1;30422 -1;30527 -1;28181 -1;30340 -1;36789 -1;36835 -1;27615 -1;32215 -1;29705 -1;33167 -1;34922 -1;37024 -1;37102 -1;37183 -1;37048 -1;37076 -1;37294 -1;37372 -1;37124 -1;37189 -1;37428 -1;37483 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08272 B09600.129;18090 B09600.162;19061 B09600.131;20037 B09600.163;20829 B09600.133;24661 B09600.164;26036 B09600.135;28141 B09600.165;30330 B09600.137;25742 B09600.166;26166 B09600.139;30422 B09600.167;30527 B09600.141;28181 B09600.168;30340 B09600.143;36789 B09600.169;36835 B09600.145;27615 B09600.170;32215 B09600.147;29705 B09600.171;33167 B09600.149;34922 B09600.172;37024 B09600.151;37102 B09600.173;37183 B09600.153;37048 B09600.174;37076 B09600.155;37294 B09600.175;37372 B09600.157;37124 B09600.176;37189 B09600.159;37428 B09600.177;37483 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-30877) 2097152, degreeTerms% "08267 1;08271 -1;18441 -1;19103 -1;20037 -1;20829 -1;25750 -1;26175 -1;28141 -1;30330 -1;25841 -1;26286 -1;30422 -1;30527 -1;30429 -1;30546 -1;36789 -1;36835 -1;28451 -1;32607 -1;29705 -1;33167 -1;37042 -1;37068 -1;37102 -1;37183 -1;37211 -1;37236 -1;37294 -1;37372 -1;37300 -1;37378 -1;37428 -1;37483 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08271 B09600.129;18441 B09600.178;19103 B09600.132;20037 B09600.163;20829 B09600.133;25750 B09600.179;26175 B09600.136;28141 B09600.165;30330 B09600.137;25841 B09600.180;26286 B09600.140;30422 B09600.167;30527 B09600.141;30429 B09600.181;30546 B09600.144;36789 B09600.169;36835 B09600.145;28451 B09600.182;32607 B09600.148;29705 B09600.171;33167 B09600.149;37042 B09600.183;37068 B09600.152;37102 B09600.173;37183 B09600.153;37211 B09600.184;37236 B09600.156;37294 B09600.175;37372 B09600.157;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2101511) 67108864, degreeTerms% "08267 1;08270 -1;18112 -1;19069 -1;24661 -1;26036 -1;25750 -1;26175 -1;28141 -1;30330 -1;20059 -1;20838 -1;28181 -1;30340 -1;30429 -1;30546 -1;36789 -1;36835 -1;27633 -1;32253 -1;34922 -1;37024 -1;37042 -1;37068 -1;37102 -1;37183 -1;29746 -1;33215 -1;37124 -1;37189 -1;37300 -1;37378 -1;37428 -1;37483 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08270 B09600.129;18112 B09600.186;19069 B09600.134;24661 B09600.164;26036 B09600.135;25750 B09600.179;26175 B09600.136;28141 B09600.165;30330 B09600.137;20059 B09600.187;20838 B09600.142;28181 B09600.168;30340 B09600.143;30429 B09600.181;30546 B09600.144;36789 B09600.169;36835 B09600.145;27633 B09600.188;32253 B09600.150;34922 B09600.172;37024 B09600.151;37042 B09600.183;37068 B09600.152;37102 B09600.173;37183 B09600.153;29746 B09600.189;33215 B09600.158;37124 B09600.176;37189 B09600.159;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-807015) 16777216, degreeTerms% "08267 1;08269 -1;18442 -1;19111 -1;25742 -1;26166 -1;25841 -1;26286 -1;30422 -1;30527 -1;20059 -1;20838 -1;28181 -1;30340 -1;30429 -1;30546 -1;36789 -1;36835 -1;28456 -1;32612 -1;37048 -1;37076 -1;37211 -1;37236 -1;37294 -1;37372 -1;29746 -1;33215 -1;37124 -1;37189 -1;37300 -1;37378 -1;37428 -1;37483 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08269 B09600.129;18442 B09600.190;19111 B09600.138;25742 B09600.166;26166 B09600.139;25841 B09600.180;26286 B09600.140;30422 B09600.167;30527 B09600.141;20059 B09600.187;20838 B09600.142;28181 B09600.168;30340 B09600.143;30429 B09600.181;30546 B09600.144;36789 B09600.169;36835 B09600.145;28456 B09600.191;32612 B09600.154;37048 B09600.174;37076 B09600.155;37211 B09600.184;37236 B09600.156;37294 B09600.175;37372 B09600.157;29746 B09600.189;33215 B09600.158;37124 B09600.176;37189 B09600.159;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1131127) 33554432, degreeTerms% "08267 1;08268 -1;25980 -1;32061 -1;27615 -1;32215 -1;28451 -1;32607 -1;29705 -1;33167 -1;27633 -1;32253 -1;34922 -1;37024 -1;37042 -1;37068 -1;37102 -1;37183 -1;28456 -1;32612 -1;37048 -1;37076 -1;37211 -1;37236 -1;37294 -1;37372 -1;29746 -1;33215 -1;37124 -1;37189 -1;37300 -1;37378 -1;37428 -1;37483 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08268 B09600.129;25980 B09600.192;32061 B09600.146;27615 B09600.170;32215 B09600.147;28451 B09600.182;32607 B09600.148;29705 B09600.171;33167 B09600.149;27633 B09600.188;32253 B09600.150;34922 B09600.172;37024 B09600.151;37042 B09600.183;37068 B09600.152;37102 B09600.173;37183 B09600.153;28456 B09600.191;32612 B09600.154;37048 B09600.174;37076 B09600.155;37211 B09600.184;37236 B09600.156;37294 B09600.175;37372 B09600.157;29746 B09600.189;33215 B09600.158;37124 B09600.176;37189 B09600.159;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-881473) 33554432, degreeTerms% "08274 1;08278 -1;17686 -1;19077 -2;19122 -2;20839 -2;26043 -1;26188 -2;30342 -2;26298 -1;30549 -2;36836 -1;32078 -1;32259 -2;32636 -2;33221 -2;37025 -1;37079 -2;37190 -2;37240 -1;37379 -2;37484 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08278 B09600.199;17686 B09600.130;19077 B09600.131;19122 B09600.132;20839 B09600.133;19077 B09600.134;26043 B09600.135;26188 B09600.136;30342 B09600.137;19122 B09600.138;26188 B09600.139;26298 B09600.140;30549 B09600.141;20839 B09600.142;30342 B09600.143;30549 B09600.144;36836 B09600.145;32078 B09600.146;32259 B09600.147;32636 B09600.148;33221 B09600.149;32259 B09600.150;37025 B09600.151;37079 B09600.152;37190 B09600.153;32636 B09600.154;37079 B09600.155;37240 B09600.156;37379 B09600.157;33221 B09600.158;37190 B09600.159;37379 B09600.160;37484 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9129) 67108864, degreeTerms% "08274 1;08277 -1;18113 -1;19077 -1;20063 -1;20839 -1;24672 -1;26043 -1;28187 -2;30342 -2;25755 -1;26188 -1;30432 -1;30549 -1;36790 -1;36836 -1;27626 -1;32259 -1;29748 -1;33221 -1;34923 -1;37025 -1;37125 -2;37190 -2;37051 -1;37079 -1;37301 -1;37379 -1;37429 -1;37484 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08277 B09600.199;18113 B09600.162;19077 B09600.131;20063 B09600.163;20839 B09600.133;24672 B09600.164;26043 B09600.135;28187 B09600.165;30342 B09600.137;25755 B09600.166;26188 B09600.139;30432 B09600.167;30549 B09600.141;28187 B09600.168;30342 B09600.143;36790 B09600.169;36836 B09600.145;27626 B09600.215;32259 B09600.147;29748 B09600.171;33221 B09600.149;34923 B09600.172;37025 B09600.151;37125 B09600.216;37190 B09600.153;37051 B09600.174;37079 B09600.155;37301 B09600.175;37379 B09600.157;37125 B09600.176;37190 B09600.159;37429 B09600.177;37484 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-71215) 2097152, degreeTerms% "08274 1;08276 -1;18461 -1;19122 -1;20063 -1;20839 -1;25755 -1;26188 -1;28187 -1;30342 -1;25847 -1;26298 -1;30432 -2;30549 -2;36790 -1;36836 -1;28472 -1;32636 -1;29748 -1;33221 -1;37051 -1;37079 -1;37125 -1;37190 -1;37215 -1;37240 -1;37301 -2;37379 -2;37429 -1;37484 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08276 B09600.199;18461 B09600.178;19122 B09600.132;20063 B09600.163;20839 B09600.133;25755 B09600.179;26188 B09600.136;28187 B09600.165;30342 B09600.137;25847 B09600.180;26298 B09600.140;30432 B09600.167;30549 B09600.141;30432 B09600.181;30549 B09600.144;36790 B09600.169;36836 B09600.145;28472 B09600.182;32636 B09600.148;29748 B09600.171;33221 B09600.149;37051 B09600.201;37079 B09600.152;37125 B09600.216;37190 B09600.153;37215 B09600.184;37240 B09600.156;37301 B09600.175;37379 B09600.157;37301 B09600.185;37379 B09600.160;37429 B09600.177;37484 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-9129) 67108864, degreeTerms% "08274 1;08277 -1;18113 -1;19077 -1;24672 -1;26043 -1;25755 -1;26188 -1;28187 -2;30342 -2;20063 -1;20839 -1;30432 -1;30549 -1;36790 -1;36836 -1;27626 -1;32259 -1;34923 -1;37025 -1;37051 -1;37079 -1;37125 -2;37190 -2;29748 -1;33221 -1;37301 -1;37379 -1;37429 -1;37484 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08277 B09600.199;18113 B09600.162;19077 B09600.131;20063 B09600.163;20839 B09600.133;24672 B09600.164;26043 B09600.135;28187 B09600.165;30342 B09600.137;25755 B09600.166;26188 B09600.139;30432 B09600.167;30549 B09600.141;28187 B09600.168;30342 B09600.143;36790 B09600.169;36836 B09600.145;27626 B09600.215;32259 B09600.147;29748 B09600.171;33221 B09600.149;34923 B09600.172;37025 B09600.151;37125 B09600.216;37190 B09600.153;37051 B09600.174;37079 B09600.155;37301 B09600.175;37379 B09600.157;37125 B09600.176;37190 B09600.159;37429 B09600.177;37484 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-71215) 2097152, degreeTerms% "08274 1;08276 -1;18461 -1;19122 -1;25755 -1;26188 -1;25847 -1;26298 -1;30432 -2;30549 -2;20063 -1;20839 -1;28187 -1;30342 -1;36790 -1;36836 -1;28472 -1;32636 -1;37051 -1;37079 -1;37215 -1;37240 -1;37301 -2;37379 -2;29748 -1;33221 -1;37125 -1;37190 -1;37429 -1;37484 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08276 B09600.199;18461 B09600.178;19122 B09600.132;20063 B09600.163;20839 B09600.133;25755 B09600.179;26188 B09600.136;28187 B09600.165;30342 B09600.137;25847 B09600.180;26298 B09600.140;30432 B09600.167;30549 B09600.141;30432 B09600.181;30549 B09600.144;36790 B09600.169;36836 B09600.145;28472 B09600.182;32636 B09600.148;29748 B09600.171;33221 B09600.149;37051 B09600.201;37079 B09600.152;37125 B09600.216;37190 B09600.153;37215 B09600.184;37240 B09600.156;37301 B09600.175;37379 B09600.157;37301 B09600.185;37379 B09600.160;37429 B09600.177;37484 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-135525) 2097152, degreeTerms% "08274 1;08275 -1;25958 -1;32078 -1;27626 -2;32259 -2;28472 -2;32636 -2;29748 -2;33221 -2;34923 -1;37025 -1;37051 -2;37079 -2;37125 -2;37190 -2;37215 -1;37240 -1;37301 -2;37379 -2;37429 -1;37484 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08275 B09600.199;25958 B09600.192;32078 B09600.146;27626 B09600.215;32259 B09600.147;28472 B09600.182;32636 B09600.148;29748 B09600.171;33221 B09600.149;27626 B09600.202;32259 B09600.150;34923 B09600.172;37025 B09600.151;37051 B09600.201;37079 B09600.152;37125 B09600.216;37190 B09600.153;28472 B09600.191;32636 B09600.154;37051 B09600.174;37079 B09600.155;37215 B09600.184;37240 B09600.156;37301 B09600.175;37379 B09600.157;29748 B09600.189;33221 B09600.158;37125 B09600.176;37190 B09600.159;37301 B09600.185;37379 B09600.160;37429 B09600.177;37484 B09600.161"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-116135) 16777216, degreeTerms% "08279 1;08283 -1;17688 -1;19078 -2;19126 -2;20840 -2;26044 -1;26192 -2;30343 -2;26302 -1;30552 -2;36839 -1;32068 -1;32234 -2;32624 -2;33188 -2;37027 -1;37083 -2;37191 -2;37244 -1;37380 -2;37485 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08283 B09600.199;17688 B09600.130;19078 B09600.131;19126 B09600.132;20840 B09600.133;19078 B09600.134;26044 B09600.135;26192 B09600.136;30343 B09600.137;19126 B09600.138;26192 B09600.139;26302 B09600.140;30552 B09600.141;20840 B09600.142;30343 B09600.143;30552 B09600.144;36839 B09600.145;32068 B09600.146;32234 B09600.147;32624 B09600.148;33188 B09600.149;32234 B09600.150;37027 B09600.151;37083 B09600.152;37191 B09600.153;32624 B09600.154;37083 B09600.155;37244 B09600.156;37380 B09600.157;33188 B09600.158;37191 B09600.159;37380 B09600.160;37485 B09600.161"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-541595) 33554432, degreeTerms% "08279 1;08282 -1;18095 -1;19078 -1;20045 -1;20840 -1;24652 -1;26044 -1;28152 -2;30343 -2;25759 -1;26192 -1;30434 -1;30552 -1;36793 -1;36839 -1;27614 -1;32234 -1;29723 -1;33188 -1;34908 -1;37027 -1;37114 -2;37191 -2;37050 -1;37083 -1;37302 -1;37380 -1;37430 -1;37485 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08282 B09600.199;18095 B09600.162;19078 B09600.131;20045 B09600.163;20840 B09600.133;24652 B09600.164;26044 B09600.135;28152 B09600.165;30343 B09600.137;25759 B09600.166;26192 B09600.139;30434 B09600.167;30552 B09600.141;28152 B09600.168;30343 B09600.143;36793 B09600.169;36839 B09600.145;27614 B09600.215;32234 B09600.147;29723 B09600.171;33188 B09600.149;34908 B09600.172;37027 B09600.151;37114 B09600.173;37191 B09600.153;37050 B09600.206;37083 B09600.155;37302 B09600.175;37380 B09600.157;37114 B09600.200;37191 B09600.159;37430 B09600.177;37485 B09600.161"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-864223) 67108864, degreeTerms% "08279 1;08281 -1;18462 -1;19126 -1;20045 -1;20840 -1;25759 -1;26192 -1;28152 -1;30343 -1;25851 -1;26302 -1;30434 -2;30552 -2;36793 -1;36839 -1;28465 -1;32624 -1;29723 -1;33188 -1;37050 -1;37083 -1;37114 -1;37191 -1;37219 -1;37244 -1;37302 -2;37380 -2;37430 -1;37485 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08281 B09600.199;18462 B09600.178;19126 B09600.132;20045 B09600.163;20840 B09600.133;25759 B09600.179;26192 B09600.136;28152 B09600.165;30343 B09600.137;25851 B09600.180;26302 B09600.140;30434 B09600.167;30552 B09600.141;30434 B09600.181;30552 B09600.144;36793 B09600.169;36839 B09600.145;28465 B09600.182;32624 B09600.148;29723 B09600.171;33188 B09600.149;37050 B09600.183;37083 B09600.152;37114 B09600.173;37191 B09600.153;37219 B09600.184;37244 B09600.156;37302 B09600.175;37380 B09600.157;37302 B09600.185;37380 B09600.160;37430 B09600.177;37485 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-541595) 33554432, degreeTerms% "08279 1;08282 -1;18095 -1;19078 -1;24652 -1;26044 -1;25759 -1;26192 -1;28152 -2;30343 -2;20045 -1;20840 -1;30434 -1;30552 -1;36793 -1;36839 -1;27614 -1;32234 -1;34908 -1;37027 -1;37050 -1;37083 -1;37114 -2;37191 -2;29723 -1;33188 -1;37302 -1;37380 -1;37430 -1;37485 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08282 B09600.199;18095 B09600.162;19078 B09600.131;20045 B09600.163;20840 B09600.133;24652 B09600.164;26044 B09600.135;28152 B09600.165;30343 B09600.137;25759 B09600.166;26192 B09600.139;30434 B09600.167;30552 B09600.141;28152 B09600.168;30343 B09600.143;36793 B09600.169;36839 B09600.145;27614 B09600.215;32234 B09600.147;29723 B09600.171;33188 B09600.149;34908 B09600.172;37027 B09600.151;37114 B09600.173;37191 B09600.153;37050 B09600.206;37083 B09600.155;37302 B09600.175;37380 B09600.157;37114 B09600.200;37191 B09600.159;37430 B09600.177;37485 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-864223) 67108864, degreeTerms% "08279 1;08281 -1;18462 -1;19126 -1;25759 -1;26192 -1;25851 -1;26302 -1;30434 -2;30552 -2;20045 -1;20840 -1;28152 -1;30343 -1;36793 -1;36839 -1;28465 -1;32624 -1;37050 -1;37083 -1;37219 -1;37244 -1;37302 -2;37380 -2;29723 -1;33188 -1;37114 -1;37191 -1;37430 -1;37485 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08281 B09600.199;18462 B09600.178;19126 B09600.132;20045 B09600.163;20840 B09600.133;25759 B09600.179;26192 B09600.136;28152 B09600.165;30343 B09600.137;25851 B09600.180;26302 B09600.140;30434 B09600.167;30552 B09600.141;30434 B09600.181;30552 B09600.144;36793 B09600.169;36839 B09600.145;28465 B09600.182;32624 B09600.148;29723 B09600.171;33188 B09600.149;37050 B09600.183;37083 B09600.152;37114 B09600.173;37191 B09600.153;37219 B09600.184;37244 B09600.156;37302 B09600.175;37380 B09600.157;37302 B09600.185;37380 B09600.160;37430 B09600.177;37485 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-168965) 33554432, degreeTerms% "08279 1;08280 -1;25960 -1;32068 -1;27614 -2;32234 -2;28465 -2;32624 -2;29723 -2;33188 -2;34908 -1;37027 -1;37050 -2;37083 -2;37114 -2;37191 -2;37219 -1;37244 -1;37302 -2;37380 -2;37430 -1;37485 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08280 B09600.199;25960 B09600.192;32068 B09600.146;27614 B09600.215;32234 B09600.147;28465 B09600.182;32624 B09600.148;29723 B09600.171;33188 B09600.149;27614 B09600.202;32234 B09600.150;34908 B09600.172;37027 B09600.151;37050 B09600.183;37083 B09600.152;37114 B09600.173;37191 B09600.153;28465 B09600.191;32624 B09600.154;37050 B09600.206;37083 B09600.155;37219 B09600.184;37244 B09600.156;37302 B09600.175;37380 B09600.157;29723 B09600.189;33188 B09600.158;37114 B09600.200;37191 B09600.159;37302 B09600.185;37380 B09600.160;37430 B09600.177;37485 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3016127) 67108864, degreeTerms% "08284 1;08290 -1;17689 -1;19079 -1;19127 -1;20841 -1;19081 -1;26045 -1;26194 -1;30344 -1;19123 -1;26189 -1;26300 -1;30551 -1;20842 -1;30345 -1;30555 -1;36840 -1;32073 -1;32241 -1;32629 -1;33196 -1;32247 -1;37028 -1;37084 -1;37192 -1;32603 -1;37081 -1;37243 -1;37381 -1;33209 -1;37193 -1;37382 -1;37486 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08290 B09600.129;17689 B09600.130;19079 B09600.131;19127 B09600.132;20841 B09600.133;19081 B09600.134;26045 B09600.135;26194 B09600.136;30344 B09600.137;19123 B09600.138;26189 B09600.139;26300 B09600.217;30551 B09600.141;20842 B09600.142;30345 B09600.143;30555 B09600.144;36840 B09600.145;32073 B09600.146;32241 B09600.147;32629 B09600.148;33196 B09600.149;32247 B09600.150;37028 B09600.151;37084 B09600.152;37192 B09600.153;32603 B09600.154;37081 B09600.155;37243 B09600.218;37381 B09600.157;33209 B09600.158;37193 B09600.159;37382 B09600.160;37486 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5274461) 67108864, degreeTerms% "08284 1;08289 -1;18101 -1;19079 -1;20052 -1;20841 -1;24666 -1;26045 -1;28167 -1;30344 -1;25756 -1;26189 -1;30433 -1;30551 -1;28173 -1;30345 -1;36794 -1;36840 -1;27621 -1;32241 -1;29730 -1;33196 -1;34914 -1;37028 -1;37120 -1;37192 -1;37048 -1;37081 -1;37303 -1;37381 -1;37124 -1;37193 -1;37431 -1;37486 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08289 B09600.129;18101 B09600.162;19079 B09600.131;20052 B09600.163;20841 B09600.133;24666 B09600.164;26045 B09600.135;28167 B09600.165;30344 B09600.137;25756 B09600.166;26189 B09600.139;30433 B09600.167;30551 B09600.141;28173 B09600.168;30345 B09600.143;36794 B09600.169;36840 B09600.145;27621 B09600.215;32241 B09600.147;29730 B09600.171;33196 B09600.149;34914 B09600.172;37028 B09600.151;37120 B09600.173;37192 B09600.153;37048 B09600.207;37081 B09600.155;37303 B09600.175;37381 B09600.157;37124 B09600.200;37193 B09600.159;37431 B09600.177;37486 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1925485) 67108864, degreeTerms% "08284 1;08288 -1;18463 -1;19127 -1;20052 -1;20841 -1;25761 -1;26194 -1;28167 -1;30344 -1;25849 -1;26300 -1;30433 -1;30551 -1;30436 -1;30555 -1;36794 -1;36840 -1;28469 -1;32629 -1;29730 -1;33196 -1;37054 -1;37084 -1;37120 -1;37192 -1;37218 -1;37243 -1;37303 -1;37381 -1;37304 -1;37382 -1;37431 -1;37486 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08288 B09600.129;18463 B09600.178;19127 B09600.132;20052 B09600.163;20841 B09600.133;25761 B09600.179;26194 B09600.136;28167 B09600.165;30344 B09600.137;25849 B09600.219;26300 B09600.217;30433 B09600.167;30551 B09600.141;30436 B09600.181;30555 B09600.144;36794 B09600.169;36840 B09600.145;28469 B09600.182;32629 B09600.148;29730 B09600.171;33196 B09600.149;37054 B09600.183;37084 B09600.152;37120 B09600.173;37192 B09600.153;37218 B09600.220;37243 B09600.218;37303 B09600.175;37381 B09600.157;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-11528049) 67108864, degreeTerms% "08284 1;08287 -1;18114 -1;19081 -1;24666 -1;26045 -1;25761 -1;26194 -1;28167 -1;30344 -1;20056 -1;20842 -1;28173 -1;30345 -1;30436 -1;30555 -1;36794 -1;36840 -1;27628 -1;32247 -1;34914 -1;37028 -1;37054 -1;37084 -1;37120 -1;37192 -1;29741 -1;33209 -1;37124 -1;37193 -1;37304 -1;37382 -1;37431 -1;37486 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08287 B09600.129;18114 B09600.186;19081 B09600.134;24666 B09600.164;26045 B09600.135;25761 B09600.179;26194 B09600.136;28167 B09600.165;30344 B09600.137;20056 B09600.187;20842 B09600.142;28173 B09600.168;30345 B09600.143;30436 B09600.181;30555 B09600.144;36794 B09600.169;36840 B09600.145;27628 B09600.188;32247 B09600.150;34914 B09600.172;37028 B09600.151;37054 B09600.183;37084 B09600.152;37120 B09600.173;37192 B09600.153;29741 B09600.189;33209 B09600.158;37124 B09600.200;37193 B09600.159;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-182641) 2097152, degreeTerms% "08284 1;08286 -1;18436 -1;19123 -1;25756 -1;26189 -1;25849 -1;26300 -1;30433 -1;30551 -1;20056 -1;20842 -1;28173 -1;30345 -1;30436 -1;30555 -1;36794 -1;36840 -1;28439 -1;32603 -1;37048 -1;37081 -1;37218 -1;37243 -1;37303 -1;37381 -1;29741 -1;33209 -1;37124 -1;37193 -1;37304 -1;37382 -1;37431 -1;37486 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08286 B09600.129;18436 B09600.190;19123 B09600.138;25756 B09600.166;26189 B09600.139;25849 B09600.219;26300 B09600.217;30433 B09600.167;30551 B09600.141;20056 B09600.187;20842 B09600.142;28173 B09600.168;30345 B09600.143;30436 B09600.181;30555 B09600.144;36794 B09600.169;36840 B09600.145;28439 B09600.191;32603 B09600.154;37048 B09600.207;37081 B09600.155;37218 B09600.220;37243 B09600.218;37303 B09600.175;37381 B09600.157;29741 B09600.189;33209 B09600.158;37124 B09600.200;37193 B09600.159;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12063955) 67108864, degreeTerms% "08284 1;08285 -1;25961 -1;32073 -1;27621 -1;32241 -1;28469 -1;32629 -1;29730 -1;33196 -1;27628 -1;32247 -1;34914 -1;37028 -1;37054 -1;37084 -1;37120 -1;37192 -1;28439 -1;32603 -1;37048 -1;37081 -1;37218 -1;37243 -1;37303 -1;37381 -1;29741 -1;33209 -1;37124 -1;37193 -1;37304 -1;37382 -1;37431 -1;37486 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08285 B09600.129;25961 B09600.192;32073 B09600.146;27621 B09600.215;32241 B09600.147;28469 B09600.182;32629 B09600.148;29730 B09600.171;33196 B09600.149;27628 B09600.188;32247 B09600.150;34914 B09600.172;37028 B09600.151;37054 B09600.183;37084 B09600.152;37120 B09600.173;37192 B09600.153;28439 B09600.191;32603 B09600.154;37048 B09600.207;37081 B09600.155;37218 B09600.220;37243 B09600.218;37303 B09600.175;37381 B09600.157;29741 B09600.189;33209 B09600.158;37124 B09600.200;37193 B09600.159;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6857789) 67108864, degreeTerms% "08291 1;08295 -1;17690 -1;19082 -2;19124 -2;20843 -2;26047 -1;26190 -2;30346 -2;26299 -1;30554 -2;36841 -1;32076 -1;32252 -2;32611 -2;33214 -2;37029 -1;37082 -2;37194 -2;37242 -1;37383 -2;37487 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08295 B09600.199;17690 B09600.130;19082 B09600.131;19124 B09600.132;20843 B09600.133;19082 B09600.134;26047 B09600.135;26190 B09600.136;30346 B09600.137;19124 B09600.138;26190 B09600.139;26299 B09600.140;30554 B09600.141;20843 B09600.142;30346 B09600.143;30554 B09600.144;36841 B09600.145;32076 B09600.146;32252 B09600.147;32611 B09600.148;33214 B09600.149;32252 B09600.150;37029 B09600.151;37082 B09600.152;37194 B09600.153;32611 B09600.154;37082 B09600.155;37242 B09600.156;37383 B09600.157;33214 B09600.158;37194 B09600.159;37383 B09600.160;37487 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2601523) 33554432, degreeTerms% "08291 1;08294 -1;18115 -1;19082 -1;20060 -1;20843 -1;24673 -1;26047 -1;28182 -2;30346 -2;25757 -1;26190 -1;30435 -1;30554 -1;36795 -1;36841 -1;27629 -1;32252 -1;29745 -1;33214 -1;34925 -1;37029 -1;37126 -2;37194 -2;37053 -1;37082 -1;37305 -1;37383 -1;37432 -1;37487 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08294 B09600.199;18115 B09600.162;19082 B09600.131;20060 B09600.163;20843 B09600.133;24673 B09600.164;26047 B09600.135;28182 B09600.165;30346 B09600.137;25757 B09600.166;26190 B09600.139;30435 B09600.167;30554 B09600.141;28182 B09600.168;30346 B09600.143;36795 B09600.169;36841 B09600.145;27629 B09600.215;32252 B09600.147;29745 B09600.171;33214 B09600.149;34925 B09600.172;37029 B09600.151;37126 B09600.216;37194 B09600.153;37053 B09600.207;37082 B09600.155;37305 B09600.175;37383 B09600.157;37126 B09600.176;37194 B09600.159;37432 B09600.177;37487 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-7193813) 67108864, degreeTerms% "08291 1;08293 -1;18443 -1;19124 -1;20060 -1;20843 -1;25757 -1;26190 -1;28182 -1;30346 -1;25848 -1;26299 -1;30435 -2;30554 -2;36795 -1;36841 -1;28454 -1;32611 -1;29745 -1;33214 -1;37053 -1;37082 -1;37126 -1;37194 -1;37217 -1;37242 -1;37305 -2;37383 -2;37432 -1;37487 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08293 B09600.199;18443 B09600.178;19124 B09600.132;20060 B09600.163;20843 B09600.133;25757 B09600.179;26190 B09600.136;28182 B09600.165;30346 B09600.137;25848 B09600.180;26299 B09600.140;30435 B09600.167;30554 B09600.141;30435 B09600.181;30554 B09600.144;36795 B09600.169;36841 B09600.145;28454 B09600.182;32611 B09600.148;29745 B09600.171;33214 B09600.149;37053 B09600.221;37082 B09600.152;37126 B09600.216;37194 B09600.153;37217 B09600.184;37242 B09600.156;37305 B09600.175;37383 B09600.157;37305 B09600.185;37383 B09600.160;37432 B09600.177;37487 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2601523) 33554432, degreeTerms% "08291 1;08294 -1;18115 -1;19082 -1;24673 -1;26047 -1;25757 -1;26190 -1;28182 -2;30346 -2;20060 -1;20843 -1;30435 -1;30554 -1;36795 -1;36841 -1;27629 -1;32252 -1;34925 -1;37029 -1;37053 -1;37082 -1;37126 -2;37194 -2;29745 -1;33214 -1;37305 -1;37383 -1;37432 -1;37487 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08294 B09600.199;18115 B09600.162;19082 B09600.131;20060 B09600.163;20843 B09600.133;24673 B09600.164;26047 B09600.135;28182 B09600.165;30346 B09600.137;25757 B09600.166;26190 B09600.139;30435 B09600.167;30554 B09600.141;28182 B09600.168;30346 B09600.143;36795 B09600.169;36841 B09600.145;27629 B09600.215;32252 B09600.147;29745 B09600.171;33214 B09600.149;34925 B09600.172;37029 B09600.151;37126 B09600.216;37194 B09600.153;37053 B09600.207;37082 B09600.155;37305 B09600.175;37383 B09600.157;37126 B09600.176;37194 B09600.159;37432 B09600.177;37487 B09600.161"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-7193813) 67108864, degreeTerms% "08291 1;08293 -1;18443 -1;19124 -1;25757 -1;26190 -1;25848 -1;26299 -1;30435 -2;30554 -2;20060 -1;20843 -1;28182 -1;30346 -1;36795 -1;36841 -1;28454 -1;32611 -1;37053 -1;37082 -1;37217 -1;37242 -1;37305 -2;37383 -2;29745 -1;33214 -1;37126 -1;37194 -1;37432 -1;37487 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08293 B09600.199;18443 B09600.178;19124 B09600.132;20060 B09600.163;20843 B09600.133;25757 B09600.179;26190 B09600.136;28182 B09600.165;30346 B09600.137;25848 B09600.180;26299 B09600.140;30435 B09600.167;30554 B09600.141;30435 B09600.181;30554 B09600.144;36795 B09600.169;36841 B09600.145;28454 B09600.182;32611 B09600.148;29745 B09600.171;33214 B09600.149;37053 B09600.221;37082 B09600.152;37126 B09600.216;37194 B09600.153;37217 B09600.184;37242 B09600.156;37305 B09600.175;37383 B09600.157;37305 B09600.185;37383 B09600.160;37432 B09600.177;37487 B09600.161"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3393181) 67108864, degreeTerms% "08291 1;08292 -1;25963 -1;32076 -1;27629 -2;32252 -2;28454 -2;32611 -2;29745 -2;33214 -2;34925 -1;37029 -1;37053 -2;37082 -2;37126 -2;37194 -2;37217 -1;37242 -1;37305 -2;37383 -2;37432 -1;37487 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08292 B09600.199;25963 B09600.192;32076 B09600.146;27629 B09600.215;32252 B09600.147;28454 B09600.182;32611 B09600.148;29745 B09600.171;33214 B09600.149;27629 B09600.202;32252 B09600.150;34925 B09600.172;37029 B09600.151;37053 B09600.221;37082 B09600.152;37126 B09600.216;37194 B09600.153;28454 B09600.191;32611 B09600.154;37053 B09600.207;37082 B09600.155;37217 B09600.184;37242 B09600.156;37305 B09600.175;37383 B09600.157;29745 B09600.189;33214 B09600.158;37126 B09600.176;37194 B09600.159;37305 B09600.185;37383 B09600.160;37432 B09600.177;37487 B09600.161"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-556075) 67108864, degreeTerms% "02553 1;02554 -1;08300 -1;09860 -2;10377 -2;11119 -2;13032 -1;13460 -2;13828 -2;14651 -1;14722 -2;15046 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02554 B09600.97;08300 B09600.98;09860 B09600.99;09860 B09600.100;13032 B09600.222;10377 B09600.102;11119 B09600.103;13460 B09600.104;13828 B09600.105;10377 B09600.203;13460 B09600.194;11119 B09600.108;13828 B09600.109;14651 B09600.204;14722 B09600.111;14722 B09600.196;15046 B09600.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-264703) 33554432, degreeTerms% "02553 1;02560 -1;05492 -1;09860 -1;07713 -1;11119 -1;07628 -1;13032 -1;10412 -2;13828 -2;09613 -1;13460 -1;12831 -1;14722 -1;13624 -1;15046 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02560 B09600.197;05492 B09600.114;07628 B09600.223;07713 B09600.116;10412 B09600.117;09613 B09600.205;10412 B09600.119;12831 B09600.120;13624 B09600.121;09860 B09600.99;13032 B09600.222;11119 B09600.103;13828 B09600.105;13460 B09600.194;13828 B09600.109;14722 B09600.111;15046 B09600.113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (49893) 67108864, degreeTerms% "02553 1;02556 -1;06336 -1;10377 -1;07713 -1;11119 -1;09613 -1;13460 -1;10412 -1;13828 -1;12517 -1;14651 -1;12831 -2;14722 -2;13624 -1;15046 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02556 B09600.197;06336 B09600.122;07713 B09600.116;09613 B09600.123;10412 B09600.117;12517 B09600.124;12831 B09600.120;12831 B09600.125;13624 B09600.121;10377 B09600.102;11119 B09600.103;13460 B09600.104;13828 B09600.105;14651 B09600.204;14722 B09600.111;14722 B09600.196;15046 B09600.113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-264703) 33554432, degreeTerms% "02553 1;02560 -1;05492 -1;09860 -1;07628 -1;13032 -1;09613 -1;13460 -1;10412 -2;13828 -2;07713 -1;11119 -1;12831 -1;14722 -1;13624 -1;15046 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02560 B09600.197;05492 B09600.114;07628 B09600.223;07713 B09600.116;10412 B09600.117;09613 B09600.205;10412 B09600.119;12831 B09600.120;13624 B09600.121;09860 B09600.99;13032 B09600.222;11119 B09600.103;13828 B09600.105;13460 B09600.194;13828 B09600.109;14722 B09600.111;15046 B09600.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (49893) 67108864, degreeTerms% "02553 1;02556 -1;06336 -1;10377 -1;09613 -1;13460 -1;12517 -1;14651 -1;12831 -2;14722 -2;07713 -1;11119 -1;10412 -1;13828 -1;13624 -1;15046 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02556 B09600.197;06336 B09600.122;07713 B09600.116;09613 B09600.123;10412 B09600.117;12517 B09600.124;12831 B09600.120;12831 B09600.125;13624 B09600.121;10377 B09600.102;11119 B09600.103;13460 B09600.104;13828 B09600.105;14651 B09600.204;14722 B09600.111;14722 B09600.196;15046 B09600.113"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-639651) 67108864, degreeTerms% "08296 1;08300 -1;17691 -1;19083 -2;19140 -2;20844 -2;26048 -1;26210 -2;30348 -2;26315 -1;30570 -2;36856 -1;32065 -1;32229 -2;32621 -2;33182 -2;37030 -1;37085 -2;37195 -2;37245 -1;37384 -2;37488 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08300 B09600.199;17691 B09600.130;19083 B09600.131;19140 B09600.132;20844 B09600.133;19083 B09600.134;26048 B09600.135;26210 B09600.136;30348 B09600.137;19140 B09600.138;26210 B09600.139;26315 B09600.140;30570 B09600.141;20844 B09600.142;30348 B09600.143;30570 B09600.144;36856 B09600.145;32065 B09600.146;32229 B09600.147;32621 B09600.148;33182 B09600.149;32229 B09600.150;37030 B09600.151;37085 B09600.224;37195 B09600.153;32621 B09600.154;37085 B09600.225;37245 B09600.226;37384 B09600.157;33182 B09600.158;37195 B09600.159;37384 B09600.160;37488 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-468649) 33554432, degreeTerms% "08296 1;08299 -1;18091 -1;19083 -1;20040 -1;20844 -1;24648 -1;26048 -1;28145 -2;30348 -2;25777 -1;26210 -1;30445 -1;30570 -1;36810 -1;36856 -1;27610 -1;32229 -1;29718 -1;33182 -1;34905 -1;37030 -1;37107 -2;37195 -2;37043 -1;37085 -1;37306 -1;37384 -1;37433 -1;37488 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08299 B09600.199;18091 B09600.162;19083 B09600.131;20040 B09600.163;20844 B09600.133;24648 B09600.164;26048 B09600.135;28145 B09600.165;30348 B09600.137;25777 B09600.166;26210 B09600.139;30445 B09600.167;30570 B09600.141;28145 B09600.168;30348 B09600.143;36810 B09600.169;36856 B09600.145;27610 B09600.215;32229 B09600.147;29718 B09600.171;33182 B09600.149;34905 B09600.172;37030 B09600.151;37107 B09600.173;37195 B09600.153;37043 B09600.206;37085 B09600.225;37306 B09600.175;37384 B09600.157;37107 B09600.200;37195 B09600.159;37433 B09600.177;37488 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (352525) 33554432, degreeTerms% "08296 1;08298 -1;18464 -1;19140 -1;20040 -1;20844 -1;25777 -1;26210 -1;28145 -1;30348 -1;25864 -1;26315 -1;30445 -2;30570 -2;36810 -1;36856 -1;28463 -1;32621 -1;29718 -1;33182 -1;37043 -1;37085 -1;37107 -1;37195 -1;37220 -1;37245 -1;37306 -2;37384 -2;37433 -1;37488 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08298 B09600.199;18464 B09600.178;19140 B09600.132;20040 B09600.163;20844 B09600.133;25777 B09600.179;26210 B09600.136;28145 B09600.165;30348 B09600.137;25864 B09600.180;26315 B09600.140;30445 B09600.167;30570 B09600.141;30445 B09600.181;30570 B09600.144;36810 B09600.169;36856 B09600.145;28463 B09600.182;32621 B09600.148;29718 B09600.171;33182 B09600.149;37043 B09600.183;37085 B09600.224;37107 B09600.173;37195 B09600.153;37220 B09600.227;37245 B09600.226;37306 B09600.175;37384 B09600.157;37306 B09600.185;37384 B09600.160;37433 B09600.177;37488 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-468649) 33554432, degreeTerms% "08296 1;08299 -1;18091 -1;19083 -1;24648 -1;26048 -1;25777 -1;26210 -1;28145 -2;30348 -2;20040 -1;20844 -1;30445 -1;30570 -1;36810 -1;36856 -1;27610 -1;32229 -1;34905 -1;37030 -1;37043 -1;37085 -1;37107 -2;37195 -2;29718 -1;33182 -1;37306 -1;37384 -1;37433 -1;37488 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08299 B09600.199;18091 B09600.162;19083 B09600.131;20040 B09600.163;20844 B09600.133;24648 B09600.164;26048 B09600.135;28145 B09600.165;30348 B09600.137;25777 B09600.166;26210 B09600.139;30445 B09600.167;30570 B09600.141;28145 B09600.168;30348 B09600.143;36810 B09600.169;36856 B09600.145;27610 B09600.215;32229 B09600.147;29718 B09600.171;33182 B09600.149;34905 B09600.172;37030 B09600.151;37107 B09600.173;37195 B09600.153;37043 B09600.206;37085 B09600.225;37306 B09600.175;37384 B09600.157;37107 B09600.200;37195 B09600.159;37433 B09600.177;37488 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09776
end
