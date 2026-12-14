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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09792
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1980613) 33554432, degreeTerms% "08371 1;08372 -1;28076 -1;32526 -1;28657 -1;32711 -1;28690 -1;32748 -1;29907 -1;33834 -1;34920 -1;35029 -1;37094 -1;37147 -1;37106 -1;37159 -1;37498 -1;37526 -1;34943 -1;35069 -1;37257 -1;37335 -1;37269 -1;37347 -1;37553 -1;37584 -1;35705 -1;35804 -1;37622 -1;37673 -1;37631 -1;37682 -1;37735 -1;37800 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08372 B09792.154;28076 B09792.217;32526 B09792.171;28657 B09792.195;32711 B09792.172;28690 B09792.207;32748 B09792.173;29907 B09792.196;33834 B09792.174;34920 B09792.213;35029 B09792.175;37094 B09792.197;37147 B09792.176;37106 B09792.208;37159 B09792.177;37498 B09792.198;37526 B09792.178;34943 B09792.216;35069 B09792.179;37257 B09792.199;37335 B09792.180;37269 B09792.209;37347 B09792.181;37553 B09792.200;37584 B09792.182;35705 B09792.214;35804 B09792.183;37622 B09792.201;37673 B09792.184;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-788693) 16777216, degreeTerms% "03166 1;03168 -1;08384 -1;10465 -1;10500 -1;11509 -1;11025 -1;13864 -1;13863 -1;14353 -1;11169 -1;14718 -1;14751 -1;15173 -1;11808 -1;15480 -1;15479 -1;15660 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03168 B09792.122;08384 B09792.228;10500 B09792.141;10465 B09792.148;11509 B09792.229;11025 B09792.127;13863 B09792.128;13864 B09792.230;14353 B09792.130;11169 B09792.231;14751 B09792.224;14718 B09792.150;15173 B09792.232;11808 B09792.135;15479 B09792.219;15480 B09792.233;15660 B09792.138"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2299073) 33554432, degreeTerms% "03166 1;03172 -1;06693 -1;10465 -1;08092 -1;11509 -1;10498 -1;13864 -1;11508 -1;14353 -1;12918 -1;14718 -1;14517 -1;15173 -1;14747 -1;15480 -1;15170 -1;15660 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03172 B09792.122;06693 B09792.234;08092 B09792.140;10498 B09792.125;11508 B09792.126;10465 B09792.148;11509 B09792.229;13864 B09792.230;14353 B09792.130;12918 B09792.235;14517 B09792.144;14747 B09792.133;15170 B09792.134;14718 B09792.150;15173 B09792.232;15480 B09792.233;15660 B09792.138"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-781087) 33554432, degreeTerms% "03166 1;03173 -1;06692 -1;10500 -1;08092 -1;11509 -1;10463 -1;13863 -1;11508 -1;14353 -1;12917 -1;14751 -1;14517 -1;15173 -1;14714 -1;15479 -1;15170 -1;15660 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03173 B09792.236;06692 B09792.139;08092 B09792.140;10463 B09792.124;11508 B09792.126;10500 B09792.141;11509 B09792.229;13863 B09792.128;14353 B09792.130;12917 B09792.143;14517 B09792.144;14714 B09792.132;15170 B09792.134;14751 B09792.224;15173 B09792.232;15479 B09792.219;15660 B09792.138"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1341475) 33554432, degreeTerms% "03166 1;03169 -1;08381 -1;11025 -1;10498 -1;13864 -1;10463 -1;13863 -1;11508 -1;14353 -1;11167 -1;11808 -1;14747 -1;15480 -1;14714 -1;15479 -1;15170 -1;15660 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03169 B09792.122;08381 B09792.123;10463 B09792.124;10498 B09792.125;11508 B09792.126;11025 B09792.127;13863 B09792.128;13864 B09792.230;14353 B09792.130;11167 B09792.131;14714 B09792.132;14747 B09792.133;15170 B09792.134;11808 B09792.135;15479 B09792.219;15480 B09792.233;15660 B09792.138"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1124071) 33554432, degreeTerms% "03166 1;03167 -1;09176 -1;11169 -1;12918 -1;14718 -1;12917 -1;14751 -1;14517 -1;15173 -1;11167 -1;11808 -1;14747 -1;15480 -1;14714 -1;15479 -1;15170 -1;15660 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03167 B09792.122;09176 B09792.153;12917 B09792.143;12918 B09792.235;14517 B09792.144;11167 B09792.131;14714 B09792.132;14747 B09792.133;15170 B09792.134;11169 B09792.231;14751 B09792.224;14718 B09792.150;15173 B09792.232;11808 B09792.135;15479 B09792.219;15480 B09792.233;15660 B09792.138"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-990525) 33554432, degreeTerms% "08378 1;08384 -1;17704 -1;19151 -1;19157 -1;20863 -1;19237 -1;26224 -1;26240 -1;30372 -1;19274 -1;26326 -1;26332 -1;30595 -1;20902 -1;30674 -1;30681 -1;36928 -1;32528 -1;32713 -1;32731 -1;33837 -1;35028 -1;37148 -1;37156 -1;37527 -1;35072 -1;37338 -1;37346 -1;37587 -1;35802 -1;37672 -1;37679 -1;37801 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08384 B09792.154;17704 B09792.155;19151 B09792.156;19157 B09792.157;20863 B09792.158;19237 B09792.159;26224 B09792.160;26240 B09792.161;30372 B09792.162;19274 B09792.163;26326 B09792.164;26332 B09792.165;30595 B09792.166;20902 B09792.167;30674 B09792.168;30681 B09792.169;36928 B09792.170;32528 B09792.171;32713 B09792.172;32731 B09792.173;33837 B09792.174;35028 B09792.175;37148 B09792.176;37156 B09792.177;37527 B09792.178;35072 B09792.179;37338 B09792.180;37346 B09792.181;37587 B09792.182;35802 B09792.183;37672 B09792.184;37679 B09792.185;37801 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (780855) 67108864, degreeTerms% "08378 1;08383 -1;18474 -1;19151 -1;20366 -1;20863 -1;25790 -1;26224 -1;28924 -1;30372 -1;25874 -1;26326 -1;30463 -1;30595 -1;30535 -1;30674 -1;36873 -1;36928 -1;28659 -1;32713 -1;29910 -1;33837 -1;37095 -1;37148 -1;37500 -1;37527 -1;37260 -1;37338 -1;37556 -1;37587 -1;37621 -1;37672 -1;37736 -1;37801 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08383 B09792.154;18474 B09792.187;19151 B09792.156;20366 B09792.188;20863 B09792.158;25790 B09792.189;26224 B09792.160;28924 B09792.190;30372 B09792.162;25874 B09792.191;26326 B09792.164;30463 B09792.192;30595 B09792.166;30535 B09792.193;30674 B09792.168;36873 B09792.194;36928 B09792.170;28659 B09792.195;32713 B09792.172;29910 B09792.196;33837 B09792.174;37095 B09792.197;37148 B09792.176;37500 B09792.198;37527 B09792.178;37260 B09792.199;37338 B09792.180;37556 B09792.200;37587 B09792.182;37621 B09792.201;37672 B09792.184;37736 B09792.202;37801 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (643133) 33554432, degreeTerms% "08378 1;08382 -1;18479 -1;19157 -1;20366 -1;20863 -1;25804 -1;26240 -1;28924 -1;30372 -1;25879 -1;26332 -1;30463 -1;30595 -1;30542 -1;30681 -1;36873 -1;36928 -1;28667 -1;32731 -1;29910 -1;33837 -1;37103 -1;37156 -1;37500 -1;37527 -1;37268 -1;37346 -1;37556 -1;37587 -1;37628 -1;37679 -1;37736 -1;37801 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08382 B09792.154;18479 B09792.203;19157 B09792.157;20366 B09792.188;20863 B09792.158;25804 B09792.204;26240 B09792.161;28924 B09792.190;30372 B09792.162;25879 B09792.205;26332 B09792.165;30463 B09792.192;30595 B09792.166;30542 B09792.206;30681 B09792.169;36873 B09792.194;36928 B09792.170;28667 B09792.207;32731 B09792.173;29910 B09792.196;33837 B09792.174;37103 B09792.208;37156 B09792.177;37500 B09792.198;37527 B09792.178;37268 B09792.209;37346 B09792.181;37556 B09792.200;37587 B09792.182;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6540531) 67108864, degreeTerms% "08378 1;08381 -1;18850 -1;19237 -1;25790 -1;26224 -1;25804 -1;26240 -1;28924 -1;30372 -1;20834 -1;20902 -1;30535 -1;30674 -1;30542 -1;30681 -1;36873 -1;36928 -1;34919 -1;35028 -1;37095 -1;37148 -1;37103 -1;37156 -1;37500 -1;37527 -1;35703 -1;35802 -1;37621 -1;37672 -1;37628 -1;37679 -1;37736 -1;37801 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08381 B09792.154;18850 B09792.211;19237 B09792.159;25790 B09792.189;26224 B09792.160;25804 B09792.204;26240 B09792.161;28924 B09792.190;30372 B09792.162;20834 B09792.212;20902 B09792.167;30535 B09792.193;30674 B09792.168;30542 B09792.206;30681 B09792.169;36873 B09792.194;36928 B09792.170;34919 B09792.213;35028 B09792.175;37095 B09792.197;37148 B09792.176;37103 B09792.208;37156 B09792.177;37500 B09792.198;37527 B09792.178;35703 B09792.214;35802 B09792.183;37621 B09792.201;37672 B09792.184;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1157691) 33554432, degreeTerms% "08378 1;08380 -1;18872 -1;19274 -1;25874 -1;26326 -1;25879 -1;26332 -1;30463 -1;30595 -1;20834 -1;20902 -1;30535 -1;30674 -1;30542 -1;30681 -1;36873 -1;36928 -1;34946 -1;35072 -1;37260 -1;37338 -1;37268 -1;37346 -1;37556 -1;37587 -1;35703 -1;35802 -1;37621 -1;37672 -1;37628 -1;37679 -1;37736 -1;37801 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08380 B09792.154;18872 B09792.215;19274 B09792.163;25874 B09792.191;26326 B09792.164;25879 B09792.205;26332 B09792.165;30463 B09792.192;30595 B09792.166;20834 B09792.212;20902 B09792.167;30535 B09792.193;30674 B09792.168;30542 B09792.206;30681 B09792.169;36873 B09792.194;36928 B09792.170;34946 B09792.216;35072 B09792.179;37260 B09792.199;37338 B09792.180;37268 B09792.209;37346 B09792.181;37556 B09792.200;37587 B09792.182;35703 B09792.214;35802 B09792.183;37621 B09792.201;37672 B09792.184;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-866965) 67108864, degreeTerms% "08378 1;08379 -1;28078 -1;32528 -1;28659 -1;32713 -1;28667 -1;32731 -1;29910 -1;33837 -1;34919 -1;35028 -1;37095 -1;37148 -1;37103 -1;37156 -1;37500 -1;37527 -1;34946 -1;35072 -1;37260 -1;37338 -1;37268 -1;37346 -1;37556 -1;37587 -1;35703 -1;35802 -1;37621 -1;37672 -1;37628 -1;37679 -1;37736 -1;37801 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08379 B09792.154;28078 B09792.217;32528 B09792.171;28659 B09792.195;32713 B09792.172;28667 B09792.207;32731 B09792.173;29910 B09792.196;33837 B09792.174;34919 B09792.213;35028 B09792.175;37095 B09792.197;37148 B09792.176;37103 B09792.208;37156 B09792.177;37500 B09792.198;37527 B09792.178;34946 B09792.216;35072 B09792.179;37260 B09792.199;37338 B09792.180;37268 B09792.209;37346 B09792.181;37556 B09792.200;37587 B09792.182;35703 B09792.214;35802 B09792.183;37621 B09792.201;37672 B09792.184;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-812965) 16777216, degreeTerms% "03182 1;03185 -1;08391 -1;10472 -1;10549 -1;11515 -1;11046 -1;13871 -1;13943 -1;14358 -1;11148 -1;14712 -1;14744 -1;15166 -1;11821 -1;15484 -1;15499 -1;15666 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03185 B09792.122;08391 B09792.123;10472 B09792.124;10549 B09792.125;11515 B09792.126;11046 B09792.127;13871 B09792.128;13943 B09792.129;14358 B09792.130;11148 B09792.131;14712 B09792.132;14744 B09792.237;15166 B09792.134;11821 B09792.135;15484 B09792.136;15499 B09792.238;15666 B09792.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2569517) 33554432, degreeTerms% "03182 1;03194 -1;06700 -1;10472 -1;08098 -1;11515 -1;10526 -1;13871 -1;11559 -1;14358 -1;12897 -1;14712 -1;14514 -1;15166 -1;14838 -1;15484 -1;15216 -1;15666 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03194 B09792.122;06700 B09792.139;08098 B09792.140;10472 B09792.124;11515 B09792.126;10526 B09792.141;11559 B09792.142;13871 B09792.128;14358 B09792.130;12897 B09792.143;14514 B09792.239;14712 B09792.132;15166 B09792.134;14838 B09792.145;15216 B09792.232;15484 B09792.136;15666 B09792.138"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-531455) 67108864, degreeTerms% "03182 1;03189 -1;06726 -1;10549 -1;08098 -1;11515 -1;10568 -1;13943 -1;11559 -1;14358 -1;12864 -1;14744 -1;14514 -1;15166 -1;14767 -1;15499 -1;15216 -1;15666 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03189 B09792.122;06726 B09792.147;08098 B09792.140;10549 B09792.125;11515 B09792.126;10568 B09792.148;11559 B09792.142;13943 B09792.129;14358 B09792.130;12864 B09792.149;14514 B09792.239;14744 B09792.237;15166 B09792.134;14767 B09792.150;15216 B09792.232;15499 B09792.238;15666 B09792.138"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5657273) 67108864, degreeTerms% "03182 1;03184 -1;08461 -1;11046 -1;10526 -1;13871 -1;10568 -1;13943 -1;11559 -1;14358 -1;11227 -1;11821 -1;14838 -1;15484 -1;14767 -1;15499 -1;15216 -1;15666 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03184 B09792.122;08461 B09792.151;10526 B09792.141;10568 B09792.148;11559 B09792.142;11046 B09792.127;13871 B09792.128;13943 B09792.129;14358 B09792.130;11227 B09792.231;14838 B09792.145;14767 B09792.150;15216 B09792.232;11821 B09792.135;15484 B09792.136;15499 B09792.238;15666 B09792.138"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-616631) 67108864, degreeTerms% "03182 1;03183 -1;09123 -1;11148 -1;12897 -1;14712 -1;12864 -1;14744 -1;14514 -1;15166 -1;11227 -1;11821 -1;14838 -1;15484 -1;14767 -1;15499 -1;15216 -1;15666 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03183 B09792.122;09123 B09792.240;12897 B09792.143;12864 B09792.149;14514 B09792.239;11148 B09792.131;14712 B09792.132;14744 B09792.237;15166 B09792.134;11227 B09792.231;14838 B09792.145;14767 B09792.150;15216 B09792.232;11821 B09792.135;15484 B09792.136;15499 B09792.238;15666 B09792.138"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (190031) 8388608, degreeTerms% "08385 1;08391 -1;17705 -1;19152 -1;19158 -1;20864 -1;19240 -1;26226 -1;26241 -1;30373 -1;19271 -1;26324 -1;26331 -1;30594 -1;20904 -1;30677 -1;30683 -1;36929 -1;32529 -1;32714 -1;32739 -1;33838 -1;35030 -1;37149 -1;37157 -1;37528 -1;35070 -1;37337 -1;37345 -1;37586 -1;35805 -1;37674 -1;37681 -1;37802 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08391 B09792.154;17705 B09792.155;19152 B09792.156;19158 B09792.157;20864 B09792.158;19240 B09792.159;26226 B09792.160;26241 B09792.161;30373 B09792.162;19271 B09792.163;26324 B09792.164;26331 B09792.165;30594 B09792.166;20904 B09792.167;30677 B09792.168;30683 B09792.169;36929 B09792.170;32529 B09792.171;32714 B09792.172;32739 B09792.173;33838 B09792.174;35030 B09792.175;37149 B09792.176;37157 B09792.177;37528 B09792.178;35070 B09792.179;37337 B09792.180;37345 B09792.181;37586 B09792.182;35805 B09792.183;37674 B09792.184;37681 B09792.185;37802 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (19157) 16777216, degreeTerms% "08385 1;08390 -1;18475 -1;19152 -1;20367 -1;20864 -1;25792 -1;26226 -1;28926 -1;30373 -1;25872 -1;26324 -1;30462 -1;30594 -1;30538 -1;30677 -1;36874 -1;36929 -1;28660 -1;32714 -1;29911 -1;33838 -1;37096 -1;37149 -1;37501 -1;37528 -1;37259 -1;37337 -1;37555 -1;37586 -1;37623 -1;37674 -1;37737 -1;37802 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08390 B09792.154;18475 B09792.187;19152 B09792.156;20367 B09792.188;20864 B09792.158;25792 B09792.189;26226 B09792.160;28926 B09792.190;30373 B09792.162;25872 B09792.191;26324 B09792.164;30462 B09792.192;30594 B09792.166;30538 B09792.193;30677 B09792.168;36874 B09792.194;36929 B09792.170;28660 B09792.195;32714 B09792.172;29911 B09792.196;33838 B09792.174;37096 B09792.197;37149 B09792.176;37501 B09792.198;37528 B09792.178;37259 B09792.199;37337 B09792.180;37555 B09792.200;37586 B09792.182;37623 B09792.201;37674 B09792.184;37737 B09792.202;37802 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (40597) 67108864, degreeTerms% "08385 1;08389 -1;18486 -1;19158 -1;20367 -1;20864 -1;25805 -1;26241 -1;28926 -1;30373 -1;25878 -1;26331 -1;30462 -1;30594 -1;30545 -1;30683 -1;36874 -1;36929 -1;28682 -1;32739 -1;29911 -1;33838 -1;37104 -1;37157 -1;37501 -1;37528 -1;37267 -1;37345 -1;37555 -1;37586 -1;37630 -1;37681 -1;37737 -1;37802 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08389 B09792.154;18486 B09792.203;19158 B09792.157;20367 B09792.188;20864 B09792.158;25805 B09792.204;26241 B09792.161;28926 B09792.190;30373 B09792.162;25878 B09792.205;26331 B09792.165;30462 B09792.192;30594 B09792.166;30545 B09792.206;30683 B09792.169;36874 B09792.194;36929 B09792.170;28682 B09792.207;32739 B09792.173;29911 B09792.196;33838 B09792.174;37104 B09792.208;37157 B09792.177;37501 B09792.198;37528 B09792.178;37267 B09792.209;37345 B09792.181;37555 B09792.200;37586 B09792.182;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6472425) 67108864, degreeTerms% "08385 1;08388 -1;18853 -1;19240 -1;25792 -1;26226 -1;25805 -1;26241 -1;28926 -1;30373 -1;20837 -1;20904 -1;30538 -1;30677 -1;30545 -1;30683 -1;36874 -1;36929 -1;34921 -1;35030 -1;37096 -1;37149 -1;37104 -1;37157 -1;37501 -1;37528 -1;35706 -1;35805 -1;37623 -1;37674 -1;37630 -1;37681 -1;37737 -1;37802 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08388 B09792.154;18853 B09792.211;19240 B09792.159;25792 B09792.189;26226 B09792.160;25805 B09792.204;26241 B09792.161;28926 B09792.190;30373 B09792.162;20837 B09792.212;20904 B09792.167;30538 B09792.193;30677 B09792.168;30545 B09792.206;30683 B09792.169;36874 B09792.194;36929 B09792.170;34921 B09792.213;35030 B09792.175;37096 B09792.197;37149 B09792.176;37104 B09792.208;37157 B09792.177;37501 B09792.198;37528 B09792.178;35706 B09792.214;35805 B09792.183;37623 B09792.201;37674 B09792.184;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-976973) 33554432, degreeTerms% "08385 1;08387 -1;18869 -1;19271 -1;25872 -1;26324 -1;25878 -1;26331 -1;30462 -1;30594 -1;20837 -1;20904 -1;30538 -1;30677 -1;30545 -1;30683 -1;36874 -1;36929 -1;34944 -1;35070 -1;37259 -1;37337 -1;37267 -1;37345 -1;37555 -1;37586 -1;35706 -1;35805 -1;37623 -1;37674 -1;37630 -1;37681 -1;37737 -1;37802 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08387 B09792.154;18869 B09792.215;19271 B09792.163;25872 B09792.191;26324 B09792.164;25878 B09792.205;26331 B09792.165;30462 B09792.192;30594 B09792.166;20837 B09792.212;20904 B09792.167;30538 B09792.193;30677 B09792.168;30545 B09792.206;30683 B09792.169;36874 B09792.194;36929 B09792.170;34944 B09792.216;35070 B09792.179;37259 B09792.199;37337 B09792.180;37267 B09792.209;37345 B09792.181;37555 B09792.200;37586 B09792.182;35706 B09792.214;35805 B09792.183;37623 B09792.201;37674 B09792.184;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2429635) 67108864, degreeTerms% "08385 1;08386 -1;28079 -1;32529 -1;28660 -1;32714 -1;28682 -1;32739 -1;29911 -1;33838 -1;34921 -1;35030 -1;37096 -1;37149 -1;37104 -1;37157 -1;37501 -1;37528 -1;34944 -1;35070 -1;37259 -1;37337 -1;37267 -1;37345 -1;37555 -1;37586 -1;35706 -1;35805 -1;37623 -1;37674 -1;37630 -1;37681 -1;37737 -1;37802 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08386 B09792.154;28079 B09792.217;32529 B09792.171;28660 B09792.195;32714 B09792.172;28682 B09792.207;32739 B09792.173;29911 B09792.196;33838 B09792.174;34921 B09792.213;35030 B09792.175;37096 B09792.197;37149 B09792.176;37104 B09792.208;37157 B09792.177;37501 B09792.198;37528 B09792.178;34944 B09792.216;35070 B09792.179;37259 B09792.199;37337 B09792.180;37267 B09792.209;37345 B09792.181;37555 B09792.200;37586 B09792.182;35706 B09792.214;35805 B09792.183;37623 B09792.201;37674 B09792.184;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2136859) 67108864, degreeTerms% "03265 1;03267 -1;08397 -1;10661 -2;11599 -1;10975 -1;14028 -2;14392 -1;11081 -1;14786 -2;15254 -1;11775 -1;15426 -2;15696 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03267 B09792.122;08397 B09792.151;10661 B09792.141;10661 B09792.148;11599 B09792.142;10975 B09792.127;14028 B09792.128;14028 B09792.129;14392 B09792.130;11081 B09792.152;14786 B09792.224;14786 B09792.225;15254 B09792.226;11775 B09792.135;15426 B09792.219;15426 B09792.137;15696 B09792.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-12439) 1048576, degreeTerms% "03265 1;03271 -1;06808 -1;10661 -1;08135 -1;11599 -1;10659 -1;14028 -1;11598 -1;14392 -1;13026 -1;14786 -1;14533 -1;15254 -1;14782 -1;15426 -1;15251 -1;15696 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03271 B09792.220;06808 B09792.139;08135 B09792.140;10659 B09792.124;11598 B09792.126;10661 B09792.141;11599 B09792.142;14028 B09792.128;14392 B09792.130;13026 B09792.143;14533 B09792.144;14782 B09792.218;15251 B09792.134;14786 B09792.224;15254 B09792.226;15426 B09792.219;15696 B09792.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-12439) 1048576, degreeTerms% "03265 1;03271 -1;06808 -1;10661 -1;08135 -1;11599 -1;10659 -1;14028 -1;11598 -1;14392 -1;13026 -1;14786 -1;14533 -1;15254 -1;14782 -1;15426 -1;15251 -1;15696 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-116109) 33554432, degreeTerms% "03265 1;03268 -1;08395 -1;10975 -1;10659 -2;14028 -2;11598 -1;14392 -1;11079 -1;11775 -1;14782 -2;15426 -2;15251 -1;15696 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03268 B09792.122;08395 B09792.123;10659 B09792.124;10659 B09792.125;11598 B09792.126;10975 B09792.127;14028 B09792.128;14028 B09792.129;14392 B09792.130;11079 B09792.131;14782 B09792.218;14782 B09792.133;15251 B09792.134;11775 B09792.135;15426 B09792.219;15426 B09792.137;15696 B09792.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-719075) 33554432, degreeTerms% "03265 1;03266 -1;09145 -1;11081 -1;13026 -2;14786 -2;14533 -1;15254 -1;11079 -1;11775 -1;14782 -2;15426 -2;15251 -1;15696 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03266 B09792.122;09145 B09792.153;13026 B09792.143;13026 B09792.149;14533 B09792.144;11079 B09792.131;14782 B09792.218;14782 B09792.133;15251 B09792.134;11081 B09792.152;14786 B09792.224;14786 B09792.225;15254 B09792.226;11775 B09792.135;15426 B09792.219;15426 B09792.137;15696 B09792.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-64393) 16777216, degreeTerms% "08392 1;08397 -1;17706 -1;19162 -2;20865 -1;19225 -1;26227 -2;30375 -1;19259 -1;26337 -2;30604 -1;20893 -1;30659 -2;36930 -1;32549 -1;32771 -2;33874 -1;35003 -1;37160 -2;37529 -1;35045 -1;37349 -2;37588 -1;35774 -1;37653 -2;37803 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08397 B09792.154;17706 B09792.155;19162 B09792.156;19162 B09792.157;20865 B09792.158;19225 B09792.159;26227 B09792.160;26227 B09792.161;30375 B09792.162;19259 B09792.163;26337 B09792.164;26337 B09792.165;30604 B09792.166;20893 B09792.167;30659 B09792.168;30659 B09792.169;36930 B09792.170;32549 B09792.171;32771 B09792.172;32771 B09792.173;33874 B09792.174;35003 B09792.175;37160 B09792.176;37160 B09792.177;37529 B09792.178;35045 B09792.179;37349 B09792.180;37349 B09792.181;37588 B09792.182;35774 B09792.183;37653 B09792.184;37653 B09792.185;37803 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-65285) 8388608, degreeTerms% "08392 1;08396 -1;18502 -1;19162 -1;20382 -1;20865 -1;25793 -1;26227 -1;28951 -1;30375 -1;25884 -1;26337 -1;30465 -1;30604 -1;30519 -1;30659 -1;36875 -1;36930 -1;28708 -1;32771 -1;29939 -1;33874 -1;37107 -1;37160 -1;37502 -1;37529 -1;37271 -1;37349 -1;37557 -1;37588 -1;37602 -1;37653 -1;37738 -1;37803 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08396 B09792.221;18502 B09792.187;19162 B09792.156;20382 B09792.188;20865 B09792.158;25793 B09792.189;26227 B09792.160;28951 B09792.190;30375 B09792.162;25884 B09792.191;26337 B09792.164;30465 B09792.192;30604 B09792.166;30519 B09792.193;30659 B09792.168;36875 B09792.194;36930 B09792.170;28708 B09792.195;32771 B09792.172;29939 B09792.196;33874 B09792.174;37107 B09792.222;37160 B09792.176;37502 B09792.223;37529 B09792.178;37271 B09792.199;37349 B09792.180;37557 B09792.200;37588 B09792.182;37602 B09792.201;37653 B09792.184;37738 B09792.202;37803 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-65285) 8388608, degreeTerms% "08392 1;08396 -1;18502 -1;19162 -1;20382 -1;20865 -1;25793 -1;26227 -1;28951 -1;30375 -1;25884 -1;26337 -1;30465 -1;30604 -1;30519 -1;30659 -1;36875 -1;36930 -1;28708 -1;32771 -1;29939 -1;33874 -1;37107 -1;37160 -1;37502 -1;37529 -1;37271 -1;37349 -1;37557 -1;37588 -1;37602 -1;37653 -1;37738 -1;37803 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-301387) 67108864, degreeTerms% "08392 1;08395 -1;18842 -1;19225 -1;25793 -2;26227 -2;28951 -1;30375 -1;20823 -1;20893 -1;30519 -2;30659 -2;36875 -1;36930 -1;34905 -1;35003 -1;37107 -2;37160 -2;37502 -1;37529 -1;35684 -1;35774 -1;37602 -2;37653 -2;37738 -1;37803 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08395 B09792.154;18842 B09792.211;19225 B09792.159;25793 B09792.189;26227 B09792.160;25793 B09792.204;26227 B09792.161;28951 B09792.190;30375 B09792.162;20823 B09792.212;20893 B09792.167;30519 B09792.193;30659 B09792.168;30519 B09792.206;30659 B09792.169;36875 B09792.194;36930 B09792.170;34905 B09792.213;35003 B09792.175;37107 B09792.222;37160 B09792.176;37107 B09792.208;37160 B09792.177;37502 B09792.223;37529 B09792.178;35684 B09792.214;35774 B09792.183;37602 B09792.201;37653 B09792.184;37602 B09792.210;37653 B09792.185;37738 B09792.202;37803 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (580911) 67108864, degreeTerms% "08392 1;08394 -1;18859 -1;19259 -1;25884 -2;26337 -2;30465 -1;30604 -1;20823 -1;20893 -1;30519 -2;30659 -2;36875 -1;36930 -1;34927 -1;35045 -1;37271 -2;37349 -2;37557 -1;37588 -1;35684 -1;35774 -1;37602 -2;37653 -2;37738 -1;37803 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08394 B09792.154;18859 B09792.215;19259 B09792.163;25884 B09792.191;26337 B09792.164;25884 B09792.205;26337 B09792.165;30465 B09792.192;30604 B09792.166;20823 B09792.212;20893 B09792.167;30519 B09792.193;30659 B09792.168;30519 B09792.206;30659 B09792.169;36875 B09792.194;36930 B09792.170;34927 B09792.216;35045 B09792.179;37271 B09792.199;37349 B09792.180;37271 B09792.209;37349 B09792.181;37557 B09792.200;37588 B09792.182;35684 B09792.214;35774 B09792.183;37602 B09792.201;37653 B09792.184;37602 B09792.210;37653 B09792.185;37738 B09792.202;37803 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (318785) 16777216, degreeTerms% "08392 1;08393 -1;28100 -1;32549 -1;28708 -2;32771 -2;29939 -1;33874 -1;34905 -1;35003 -1;37107 -2;37160 -2;37502 -1;37529 -1;34927 -1;35045 -1;37271 -2;37349 -2;37557 -1;37588 -1;35684 -1;35774 -1;37602 -2;37653 -2;37738 -1;37803 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08393 B09792.154;28100 B09792.217;32549 B09792.171;28708 B09792.195;32771 B09792.172;28708 B09792.207;32771 B09792.173;29939 B09792.196;33874 B09792.174;34905 B09792.213;35003 B09792.175;37107 B09792.222;37160 B09792.176;37107 B09792.208;37160 B09792.177;37502 B09792.223;37529 B09792.178;34927 B09792.216;35045 B09792.179;37271 B09792.199;37349 B09792.180;37271 B09792.209;37349 B09792.181;37557 B09792.200;37588 B09792.182;35684 B09792.214;35774 B09792.183;37602 B09792.201;37653 B09792.184;37602 B09792.210;37653 B09792.185;37738 B09792.202;37803 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (383259) 67108864, degreeTerms% "08398 1;08403 -1;17707 -1;19164 -2;20867 -1;19228 -1;26230 -2;30377 -1;19262 -1;26339 -2;30605 -1;20895 -1;30662 -2;36931 -1;32547 -1;32769 -2;33872 -1;35005 -1;37161 -2;37530 -1;35047 -1;37350 -2;37589 -1;35776 -1;37656 -2;37804 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08403 B09792.154;17707 B09792.155;19164 B09792.156;19164 B09792.157;20867 B09792.158;19228 B09792.159;26230 B09792.160;26230 B09792.161;30377 B09792.162;19262 B09792.163;26339 B09792.164;26339 B09792.165;30605 B09792.166;20895 B09792.167;30662 B09792.168;30662 B09792.169;36931 B09792.170;32547 B09792.171;32769 B09792.172;32769 B09792.173;33872 B09792.174;35005 B09792.175;37161 B09792.176;37161 B09792.177;37530 B09792.178;35047 B09792.179;37350 B09792.180;37350 B09792.181;37589 B09792.182;35776 B09792.183;37656 B09792.184;37656 B09792.185;37804 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1348967) 67108864, degreeTerms% "08398 1;08402 -1;18503 -1;19164 -1;20383 -1;20867 -1;25795 -1;26230 -1;28952 -1;30377 -1;25885 -1;26339 -1;30466 -1;30605 -1;30522 -1;30662 -1;36876 -1;36931 -1;28705 -1;32769 -1;29937 -1;33872 -1;37108 -1;37161 -1;37503 -1;37530 -1;37272 -1;37350 -1;37558 -1;37589 -1;37605 -1;37656 -1;37739 -1;37804 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08402 B09792.221;18503 B09792.187;19164 B09792.156;20383 B09792.188;20867 B09792.158;25795 B09792.189;26230 B09792.160;28952 B09792.190;30377 B09792.162;25885 B09792.191;26339 B09792.164;30466 B09792.192;30605 B09792.166;30522 B09792.193;30662 B09792.168;36876 B09792.194;36931 B09792.170;28705 B09792.195;32769 B09792.172;29937 B09792.196;33872 B09792.174;37108 B09792.222;37161 B09792.176;37503 B09792.223;37530 B09792.178;37272 B09792.199;37350 B09792.180;37558 B09792.200;37589 B09792.182;37605 B09792.201;37656 B09792.184;37739 B09792.202;37804 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1348967) 67108864, degreeTerms% "08398 1;08402 -1;18503 -1;19164 -1;20383 -1;20867 -1;25795 -1;26230 -1;28952 -1;30377 -1;25885 -1;26339 -1;30466 -1;30605 -1;30522 -1;30662 -1;36876 -1;36931 -1;28705 -1;32769 -1;29937 -1;33872 -1;37108 -1;37161 -1;37503 -1;37530 -1;37272 -1;37350 -1;37558 -1;37589 -1;37605 -1;37656 -1;37739 -1;37804 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (725263) 67108864, degreeTerms% "08398 1;08401 -1;18844 -1;19228 -1;25795 -2;26230 -2;28952 -1;30377 -1;20825 -1;20895 -1;30522 -2;30662 -2;36876 -1;36931 -1;34906 -1;35005 -1;37108 -2;37161 -2;37503 -1;37530 -1;35685 -1;35776 -1;37605 -2;37656 -2;37739 -1;37804 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08401 B09792.154;18844 B09792.211;19228 B09792.159;25795 B09792.189;26230 B09792.160;25795 B09792.204;26230 B09792.161;28952 B09792.190;30377 B09792.162;20825 B09792.212;20895 B09792.167;30522 B09792.193;30662 B09792.168;30522 B09792.206;30662 B09792.169;36876 B09792.194;36931 B09792.170;34906 B09792.213;35005 B09792.175;37108 B09792.222;37161 B09792.176;37108 B09792.208;37161 B09792.177;37503 B09792.223;37530 B09792.178;35685 B09792.214;35776 B09792.183;37605 B09792.201;37656 B09792.184;37605 B09792.210;37656 B09792.185;37739 B09792.202;37804 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-349823) 16777216, degreeTerms% "08398 1;08400 -1;18861 -1;19262 -1;25885 -2;26339 -2;30466 -1;30605 -1;20825 -1;20895 -1;30522 -2;30662 -2;36876 -1;36931 -1;34928 -1;35047 -1;37272 -2;37350 -2;37558 -1;37589 -1;35685 -1;35776 -1;37605 -2;37656 -2;37739 -1;37804 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08400 B09792.154;18861 B09792.215;19262 B09792.163;25885 B09792.191;26339 B09792.164;25885 B09792.205;26339 B09792.165;30466 B09792.192;30605 B09792.166;20825 B09792.212;20895 B09792.167;30522 B09792.193;30662 B09792.168;30522 B09792.206;30662 B09792.169;36876 B09792.194;36931 B09792.170;34928 B09792.216;35047 B09792.179;37272 B09792.199;37350 B09792.180;37272 B09792.209;37350 B09792.181;37558 B09792.200;37589 B09792.182;35685 B09792.214;35776 B09792.183;37605 B09792.201;37656 B09792.184;37605 B09792.210;37656 B09792.185;37739 B09792.202;37804 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1156215) 67108864, degreeTerms% "08398 1;08399 -1;28097 -1;32547 -1;28705 -2;32769 -2;29937 -1;33872 -1;34906 -1;35005 -1;37108 -2;37161 -2;37503 -1;37530 -1;34928 -1;35047 -1;37272 -2;37350 -2;37558 -1;37589 -1;35685 -1;35776 -1;37605 -2;37656 -2;37739 -1;37804 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08399 B09792.154;28097 B09792.217;32547 B09792.171;28705 B09792.195;32769 B09792.172;28705 B09792.207;32769 B09792.173;29937 B09792.196;33872 B09792.174;34906 B09792.213;35005 B09792.175;37108 B09792.222;37161 B09792.176;37108 B09792.208;37161 B09792.177;37503 B09792.223;37530 B09792.178;34928 B09792.216;35047 B09792.179;37272 B09792.199;37350 B09792.180;37272 B09792.209;37350 B09792.181;37558 B09792.200;37589 B09792.182;35685 B09792.214;35776 B09792.183;37605 B09792.201;37656 B09792.184;37605 B09792.210;37656 B09792.185;37739 B09792.202;37804 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (211969) 67108864, degreeTerms% "03200 1;03202 -1;08410 -1;10507 -1;10675 -1;11567 -1;10981 -1;13877 -1;13988 -1;14364 -1;11114 -1;14800 -1;14825 -1;15236 -1;11780 -1;15432 -1;15438 -1;15672 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03202 B09792.122;08410 B09792.151;10507 B09792.141;10675 B09792.148;11567 B09792.142;10981 B09792.127;13877 B09792.128;13988 B09792.129;14364 B09792.130;11114 B09792.152;14800 B09792.224;14825 B09792.225;15236 B09792.146;11780 B09792.135;15432 B09792.219;15438 B09792.137;15672 B09792.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-282347) 33554432, degreeTerms% "03200 1;03214 -1;06706 -1;10507 -1;08103 -1;11567 -1;10449 -1;13877 -1;11521 -1;14364 -1;12924 -1;14800 -1;14521 -1;15236 -1;14697 -1;15432 -1;15184 -1;15672 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03214 B09792.122;06706 B09792.139;08103 B09792.140;10449 B09792.124;11521 B09792.126;10507 B09792.141;11567 B09792.142;13877 B09792.128;14364 B09792.130;12924 B09792.143;14521 B09792.144;14697 B09792.218;15184 B09792.134;14800 B09792.224;15236 B09792.146;15432 B09792.219;15672 B09792.138"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-385595) 33554432, degreeTerms% "03200 1;03209 -1;06789 -1;10675 -1;08103 -1;11567 -1;10631 -1;13988 -1;11521 -1;14364 -1;13019 -1;14825 -1;14521 -1;15236 -1;14729 -1;15438 -1;15184 -1;15672 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03209 B09792.122;06789 B09792.147;08103 B09792.140;10631 B09792.125;11521 B09792.126;10675 B09792.148;11567 B09792.142;13988 B09792.129;14364 B09792.130;13019 B09792.149;14521 B09792.144;14729 B09792.133;15184 B09792.134;14825 B09792.225;15236 B09792.146;15438 B09792.137;15672 B09792.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-122567) 33554432, degreeTerms% "03200 1;03205 -1;08353 -1;10981 -1;10449 -1;13877 -1;10631 -1;13988 -1;11521 -1;14364 -1;11086 -1;11780 -1;14697 -1;15432 -1;14729 -1;15438 -1;15184 -1;15672 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03205 B09792.122;08353 B09792.123;10449 B09792.124;10631 B09792.125;11521 B09792.126;10981 B09792.127;13877 B09792.128;13988 B09792.129;14364 B09792.130;11086 B09792.131;14697 B09792.218;14729 B09792.133;15184 B09792.134;11780 B09792.135;15432 B09792.219;15438 B09792.137;15672 B09792.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1632503) 67108864, degreeTerms% "03200 1;03201 -1;09151 -1;11114 -1;12924 -1;14800 -1;13019 -1;14825 -1;14521 -1;15236 -1;11086 -1;11780 -1;14697 -1;15432 -1;14729 -1;15438 -1;15184 -1;15672 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03201 B09792.122;09151 B09792.153;12924 B09792.143;13019 B09792.149;14521 B09792.144;11086 B09792.131;14697 B09792.218;14729 B09792.133;15184 B09792.134;11114 B09792.152;14800 B09792.224;14825 B09792.225;15236 B09792.146;11780 B09792.135;15432 B09792.219;15438 B09792.137;15672 B09792.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-324853) 67108864, degreeTerms% "08404 1;08410 -1;17708 -1;19165 -1;19168 -1;20868 -1;19229 -1;26231 -1;26234 -1;30378 -1;19265 -1;26341 -1;26345 -1;30608 -1;20896 -1;30663 -1;30664 -1;36935 -1;32538 -1;32736 -1;32757 -1;33859 -1;35008 -1;37165 -1;37167 -1;37533 -1;35051 -1;37355 -1;37357 -1;37593 -1;35779 -1;37661 -1;37662 -1;37805 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08410 B09792.154;17708 B09792.155;19165 B09792.156;19168 B09792.157;20868 B09792.158;19229 B09792.159;26231 B09792.160;26234 B09792.161;30378 B09792.162;19265 B09792.163;26341 B09792.164;26345 B09792.165;30608 B09792.166;20896 B09792.167;30663 B09792.168;30664 B09792.169;36935 B09792.170;32538 B09792.171;32736 B09792.172;32757 B09792.173;33859 B09792.174;35008 B09792.175;37165 B09792.176;37167 B09792.177;37533 B09792.178;35051 B09792.179;37355 B09792.180;37357 B09792.181;37593 B09792.182;35779 B09792.183;37661 B09792.184;37662 B09792.185;37805 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-31191) 4194304, degreeTerms% "08404 1;08409 -1;18480 -1;19165 -1;20374 -1;20868 -1;25796 -1;26231 -1;28936 -1;30378 -1;25887 -1;26341 -1;30468 -1;30608 -1;30523 -1;30663 -1;36880 -1;36935 -1;28672 -1;32736 -1;29929 -1;33859 -1;37111 -1;37165 -1;37506 -1;37533 -1;37277 -1;37355 -1;37562 -1;37593 -1;37610 -1;37661 -1;37740 -1;37805 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08409 B09792.154;18480 B09792.187;19165 B09792.156;20374 B09792.188;20868 B09792.158;25796 B09792.189;26231 B09792.160;28936 B09792.190;30378 B09792.162;25887 B09792.191;26341 B09792.164;30468 B09792.192;30608 B09792.166;30523 B09792.193;30663 B09792.168;36880 B09792.194;36935 B09792.170;28672 B09792.195;32736 B09792.172;29929 B09792.196;33859 B09792.174;37111 B09792.197;37165 B09792.176;37506 B09792.198;37533 B09792.178;37277 B09792.199;37355 B09792.180;37562 B09792.200;37593 B09792.182;37610 B09792.201;37661 B09792.184;37740 B09792.202;37805 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-354239) 67108864, degreeTerms% "08404 1;08408 -1;18504 -1;19168 -1;20374 -1;20868 -1;25799 -1;26234 -1;28936 -1;30378 -1;25891 -1;26345 -1;30468 -1;30608 -1;30525 -1;30664 -1;36880 -1;36935 -1;28698 -1;32757 -1;29929 -1;33859 -1;37113 -1;37167 -1;37506 -1;37533 -1;37279 -1;37357 -1;37562 -1;37593 -1;37611 -1;37662 -1;37740 -1;37805 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08408 B09792.154;18504 B09792.203;19168 B09792.157;20374 B09792.188;20868 B09792.158;25799 B09792.204;26234 B09792.161;28936 B09792.190;30378 B09792.162;25891 B09792.205;26345 B09792.165;30468 B09792.192;30608 B09792.166;30525 B09792.206;30664 B09792.169;36880 B09792.194;36935 B09792.170;28698 B09792.207;32757 B09792.173;29929 B09792.196;33859 B09792.174;37113 B09792.208;37167 B09792.177;37506 B09792.198;37533 B09792.178;37279 B09792.209;37357 B09792.181;37562 B09792.200;37593 B09792.182;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (316643) 67108864, degreeTerms% "08404 1;08407 -1;18843 -1;19229 -1;25796 -1;26231 -1;25799 -1;26234 -1;28936 -1;30378 -1;20826 -1;20896 -1;30523 -1;30663 -1;30525 -1;30664 -1;36880 -1;36935 -1;34907 -1;35008 -1;37111 -1;37165 -1;37113 -1;37167 -1;37506 -1;37533 -1;35688 -1;35779 -1;37610 -1;37661 -1;37611 -1;37662 -1;37740 -1;37805 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08407 B09792.154;18843 B09792.241;19229 B09792.159;25796 B09792.189;26231 B09792.160;25799 B09792.204;26234 B09792.161;28936 B09792.190;30378 B09792.162;20826 B09792.212;20896 B09792.167;30523 B09792.193;30663 B09792.168;30525 B09792.206;30664 B09792.169;36880 B09792.194;36935 B09792.170;34907 B09792.242;35008 B09792.175;37111 B09792.197;37165 B09792.176;37113 B09792.208;37167 B09792.177;37506 B09792.198;37533 B09792.178;35688 B09792.214;35779 B09792.183;37610 B09792.201;37661 B09792.184;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-109127) 16777216, degreeTerms% "08404 1;08406 -1;18864 -1;19265 -1;25887 -1;26341 -1;25891 -1;26345 -1;30468 -1;30608 -1;20826 -1;20896 -1;30523 -1;30663 -1;30525 -1;30664 -1;36880 -1;36935 -1;34932 -1;35051 -1;37277 -1;37355 -1;37279 -1;37357 -1;37562 -1;37593 -1;35688 -1;35779 -1;37610 -1;37661 -1;37611 -1;37662 -1;37740 -1;37805 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08406 B09792.154;18864 B09792.215;19265 B09792.163;25887 B09792.191;26341 B09792.164;25891 B09792.205;26345 B09792.165;30468 B09792.192;30608 B09792.166;20826 B09792.212;20896 B09792.167;30523 B09792.193;30663 B09792.168;30525 B09792.206;30664 B09792.169;36880 B09792.194;36935 B09792.170;34932 B09792.216;35051 B09792.179;37277 B09792.199;37355 B09792.180;37279 B09792.209;37357 B09792.181;37562 B09792.200;37593 B09792.182;35688 B09792.214;35779 B09792.183;37610 B09792.201;37661 B09792.184;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1078817) 67108864, degreeTerms% "08404 1;08405 -1;28089 -1;32538 -1;28672 -1;32736 -1;28698 -1;32757 -1;29929 -1;33859 -1;34907 -1;35008 -1;37111 -1;37165 -1;37113 -1;37167 -1;37506 -1;37533 -1;34932 -1;35051 -1;37277 -1;37355 -1;37279 -1;37357 -1;37562 -1;37593 -1;35688 -1;35779 -1;37610 -1;37661 -1;37611 -1;37662 -1;37740 -1;37805 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08405 B09792.154;28089 B09792.217;32538 B09792.171;28672 B09792.195;32736 B09792.172;28698 B09792.207;32757 B09792.173;29929 B09792.196;33859 B09792.174;34907 B09792.242;35008 B09792.175;37111 B09792.197;37165 B09792.176;37113 B09792.208;37167 B09792.177;37506 B09792.198;37533 B09792.178;34932 B09792.216;35051 B09792.179;37277 B09792.199;37355 B09792.180;37279 B09792.209;37357 B09792.181;37562 B09792.200;37593 B09792.182;35688 B09792.214;35779 B09792.183;37610 B09792.201;37661 B09792.184;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-902029) 16777216, degreeTerms% "03249 1;03251 -1;08417 -1;10556 -1;10682 -1;11592 -1;10994 -1;13955 -1;14015 -1;14386 -1;11101 -1;14757 -1;14811 -1;15230 -1;11786 -1;15445 -1;15450 -1;15690 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03251 B09792.122;08417 B09792.151;10556 B09792.141;10682 B09792.148;11592 B09792.142;10994 B09792.127;13955 B09792.128;14015 B09792.129;14386 B09792.130;11101 B09792.152;14757 B09792.145;14811 B09792.225;15230 B09792.226;11786 B09792.135;15445 B09792.219;15450 B09792.137;15690 B09792.138"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-355759) 33554432, degreeTerms% "03249 1;03259 -1;06738 -1;10556 -1;08130 -1;11592 -1;10554 -1;13955 -1;11591 -1;14386 -1;12870 -1;14757 -1;14528 -1;15230 -1;14753 -1;15445 -1;15227 -1;15690 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03259 B09792.122;06738 B09792.139;08130 B09792.140;10554 B09792.124;11591 B09792.126;10556 B09792.141;11592 B09792.142;13955 B09792.128;14386 B09792.130;12870 B09792.143;14528 B09792.227;14753 B09792.132;15227 B09792.134;14757 B09792.145;15230 B09792.226;15445 B09792.219;15690 B09792.138"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1678183) 67108864, degreeTerms% "03249 1;03255 -1;06802 -1;10682 -1;08130 -1;11592 -1;10680 -1;14015 -1;11591 -1;14386 -1;12981 -1;14811 -1;14528 -1;15230 -1;14807 -1;15450 -1;15227 -1;15690 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03255 B09792.122;06802 B09792.147;08130 B09792.140;10680 B09792.125;11591 B09792.126;10682 B09792.148;11592 B09792.142;14015 B09792.129;14386 B09792.130;12981 B09792.149;14528 B09792.227;14807 B09792.133;15227 B09792.134;14811 B09792.225;15230 B09792.226;15450 B09792.137;15690 B09792.138"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4955481) 67108864, degreeTerms% "03249 1;03252 -1;08414 -1;10994 -1;10554 -1;13955 -1;10680 -1;14015 -1;11591 -1;14386 -1;11099 -1;11786 -1;14753 -1;15445 -1;14807 -1;15450 -1;15227 -1;15690 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03252 B09792.122;08414 B09792.123;10554 B09792.124;10680 B09792.125;11591 B09792.126;10994 B09792.127;13955 B09792.128;14015 B09792.129;14386 B09792.130;11099 B09792.131;14753 B09792.132;14807 B09792.133;15227 B09792.134;11786 B09792.135;15445 B09792.219;15450 B09792.137;15690 B09792.138"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-562047) 67108864, degreeTerms% "03249 1;03250 -1;09109 -1;11101 -1;12870 -1;14757 -1;12981 -1;14811 -1;14528 -1;15230 -1;11099 -1;11786 -1;14753 -1;15445 -1;14807 -1;15450 -1;15227 -1;15690 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03250 B09792.122;09109 B09792.153;12870 B09792.143;12981 B09792.149;14528 B09792.227;11099 B09792.131;14753 B09792.132;14807 B09792.133;15227 B09792.134;11101 B09792.152;14757 B09792.145;14811 B09792.225;15230 B09792.226;11786 B09792.135;15445 B09792.219;15450 B09792.137;15690 B09792.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-856803) 67108864, degreeTerms% "08411 1;08417 -1;17709 -1;19166 -1;19169 -1;20870 -1;19231 -1;26232 -1;26236 -1;30380 -1;19263 -1;26340 -1;26343 -1;30607 -1;20897 -1;30665 -1;30666 -1;36936 -1;32543 -1;32744 -1;32762 -1;33865 -1;35009 -1;37166 -1;37168 -1;37534 -1;35050 -1;37354 -1;37356 -1;37592 -1;35781 -1;37663 -1;37664 -1;37806 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08417 B09792.154;17709 B09792.155;19166 B09792.156;19169 B09792.157;20870 B09792.158;19231 B09792.159;26232 B09792.160;26236 B09792.161;30380 B09792.162;19263 B09792.163;26340 B09792.164;26343 B09792.165;30607 B09792.166;20897 B09792.167;30665 B09792.168;30666 B09792.169;36936 B09792.170;32543 B09792.171;32744 B09792.172;32762 B09792.173;33865 B09792.174;35009 B09792.175;37166 B09792.176;37168 B09792.177;37534 B09792.178;35050 B09792.179;37354 B09792.180;37356 B09792.181;37592 B09792.182;35781 B09792.183;37663 B09792.184;37664 B09792.185;37806 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-759653) 67108864, degreeTerms% "08411 1;08416 -1;18487 -1;19166 -1;20380 -1;20870 -1;25797 -1;26232 -1;28948 -1;30380 -1;25886 -1;26340 -1;30467 -1;30607 -1;30526 -1;30665 -1;36881 -1;36936 -1;28687 -1;32744 -1;29934 -1;33865 -1;37112 -1;37166 -1;37507 -1;37534 -1;37276 -1;37354 -1;37561 -1;37592 -1;37612 -1;37663 -1;37741 -1;37806 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08416 B09792.154;18487 B09792.187;19166 B09792.156;20380 B09792.188;20870 B09792.158;25797 B09792.189;26232 B09792.160;28948 B09792.190;30380 B09792.162;25886 B09792.191;26340 B09792.164;30467 B09792.192;30607 B09792.166;30526 B09792.193;30665 B09792.168;36881 B09792.194;36936 B09792.170;28687 B09792.195;32744 B09792.172;29934 B09792.196;33865 B09792.174;37112 B09792.222;37166 B09792.176;37507 B09792.223;37534 B09792.178;37276 B09792.199;37354 B09792.180;37561 B09792.200;37592 B09792.182;37612 B09792.201;37663 B09792.184;37741 B09792.202;37806 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-238719) 16777216, degreeTerms% "08411 1;08415 -1;18505 -1;19169 -1;20380 -1;20870 -1;25801 -1;26236 -1;28948 -1;30380 -1;25889 -1;26343 -1;30467 -1;30607 -1;30528 -1;30666 -1;36881 -1;36936 -1;28702 -1;32762 -1;29934 -1;33865 -1;37114 -1;37168 -1;37507 -1;37534 -1;37278 -1;37356 -1;37561 -1;37592 -1;37613 -1;37664 -1;37741 -1;37806 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08415 B09792.154;18505 B09792.203;19169 B09792.157;20380 B09792.188;20870 B09792.158;25801 B09792.204;26236 B09792.161;28948 B09792.190;30380 B09792.162;25889 B09792.205;26343 B09792.165;30467 B09792.192;30607 B09792.166;30528 B09792.206;30666 B09792.169;36881 B09792.194;36936 B09792.170;28702 B09792.207;32762 B09792.173;29934 B09792.196;33865 B09792.174;37114 B09792.208;37168 B09792.177;37507 B09792.223;37534 B09792.178;37278 B09792.209;37356 B09792.181;37561 B09792.200;37592 B09792.182;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1438195) 67108864, degreeTerms% "08411 1;08414 -1;18845 -1;19231 -1;25797 -1;26232 -1;25801 -1;26236 -1;28948 -1;30380 -1;20828 -1;20897 -1;30526 -1;30665 -1;30528 -1;30666 -1;36881 -1;36936 -1;34908 -1;35009 -1;37112 -1;37166 -1;37114 -1;37168 -1;37507 -1;37534 -1;35690 -1;35781 -1;37612 -1;37663 -1;37613 -1;37664 -1;37741 -1;37806 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08414 B09792.154;18845 B09792.211;19231 B09792.159;25797 B09792.189;26232 B09792.160;25801 B09792.204;26236 B09792.161;28948 B09792.190;30380 B09792.162;20828 B09792.212;20897 B09792.167;30526 B09792.193;30665 B09792.168;30528 B09792.206;30666 B09792.169;36881 B09792.194;36936 B09792.170;34908 B09792.213;35009 B09792.175;37112 B09792.222;37166 B09792.176;37114 B09792.208;37168 B09792.177;37507 B09792.223;37534 B09792.178;35690 B09792.214;35781 B09792.183;37612 B09792.201;37663 B09792.184;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-939497) 33554432, degreeTerms% "08411 1;08413 -1;18862 -1;19263 -1;25886 -1;26340 -1;25889 -1;26343 -1;30467 -1;30607 -1;20828 -1;20897 -1;30526 -1;30665 -1;30528 -1;30666 -1;36881 -1;36936 -1;34931 -1;35050 -1;37276 -1;37354 -1;37278 -1;37356 -1;37561 -1;37592 -1;35690 -1;35781 -1;37612 -1;37663 -1;37613 -1;37664 -1;37741 -1;37806 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08413 B09792.154;18862 B09792.215;19263 B09792.163;25886 B09792.191;26340 B09792.164;25889 B09792.205;26343 B09792.165;30467 B09792.192;30607 B09792.166;20828 B09792.212;20897 B09792.167;30526 B09792.193;30665 B09792.168;30528 B09792.206;30666 B09792.169;36881 B09792.194;36936 B09792.170;34931 B09792.216;35050 B09792.179;37276 B09792.199;37354 B09792.180;37278 B09792.209;37356 B09792.181;37561 B09792.200;37592 B09792.182;35690 B09792.214;35781 B09792.183;37612 B09792.201;37663 B09792.184;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (468413) 16777216, degreeTerms% "08411 1;08412 -1;28094 -1;32543 -1;28687 -1;32744 -1;28702 -1;32762 -1;29934 -1;33865 -1;34908 -1;35009 -1;37112 -1;37166 -1;37114 -1;37168 -1;37507 -1;37534 -1;34931 -1;35050 -1;37276 -1;37354 -1;37278 -1;37356 -1;37561 -1;37592 -1;35690 -1;35781 -1;37612 -1;37663 -1;37613 -1;37664 -1;37741 -1;37806 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08412 B09792.154;28094 B09792.217;32543 B09792.171;28687 B09792.195;32744 B09792.172;28702 B09792.207;32762 B09792.173;29934 B09792.196;33865 B09792.174;34908 B09792.213;35009 B09792.175;37112 B09792.222;37166 B09792.176;37114 B09792.208;37168 B09792.177;37507 B09792.223;37534 B09792.178;34931 B09792.216;35050 B09792.179;37276 B09792.199;37354 B09792.180;37278 B09792.209;37356 B09792.181;37561 B09792.200;37592 B09792.182;35690 B09792.214;35781 B09792.183;37612 B09792.201;37663 B09792.184;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-10117) 4194304, degreeTerms% "08418 1;08423 -1;17710 -1;19177 -2;20871 -1;19246 -1;26254 -2;30382 -1;19280 -1;26354 -2;30610 -1;20905 -1;30686 -2;36937 -1;32545 -1;32768 -2;33871 -1;35018 -1;37169 -2;37535 -1;35060 -1;37358 -2;37594 -1;35791 -1;37683 -2;37807 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08423 B09792.154;17710 B09792.155;19177 B09792.156;19177 B09792.157;20871 B09792.158;19246 B09792.159;26254 B09792.160;26254 B09792.161;30382 B09792.162;19280 B09792.163;26354 B09792.164;26354 B09792.165;30610 B09792.166;20905 B09792.167;30686 B09792.168;30686 B09792.169;36937 B09792.170;32545 B09792.171;32768 B09792.172;32768 B09792.173;33871 B09792.174;35018 B09792.175;37169 B09792.176;37169 B09792.177;37535 B09792.178;35060 B09792.179;37358 B09792.180;37358 B09792.181;37594 B09792.182;35791 B09792.183;37683 B09792.184;37683 B09792.185;37807 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-476239) 67108864, degreeTerms% "08418 1;08422 -1;18506 -1;19177 -1;20384 -1;20871 -1;25810 -1;26254 -1;28954 -1;30382 -1;25892 -1;26354 -1;30470 -1;30610 -1;30549 -1;30686 -1;36882 -1;36937 -1;28703 -1;32768 -1;29936 -1;33871 -1;37115 -1;37169 -1;37508 -1;37535 -1;37280 -1;37358 -1;37563 -1;37594 -1;37632 -1;37683 -1;37742 -1;37807 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08422 B09792.221;18506 B09792.187;19177 B09792.156;20384 B09792.188;20871 B09792.158;25810 B09792.189;26254 B09792.160;28954 B09792.190;30382 B09792.162;25892 B09792.191;26354 B09792.164;30470 B09792.192;30610 B09792.166;30549 B09792.193;30686 B09792.168;36882 B09792.194;36937 B09792.170;28703 B09792.195;32768 B09792.172;29936 B09792.196;33871 B09792.174;37115 B09792.222;37169 B09792.176;37508 B09792.223;37535 B09792.178;37280 B09792.199;37358 B09792.180;37563 B09792.200;37594 B09792.182;37632 B09792.201;37683 B09792.184;37742 B09792.202;37807 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09968
end
