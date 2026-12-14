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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749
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
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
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
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3841857) 67108864, degreeTerms% "08332 1;08334 -1;18439 -1;19133 -1;20057 -1;20856 -1;25768 -1;26201 -1;28180 -1;30363 -1;25852 -1;26303 -1;30449 -2;30579 -2;36816 -1;36862 -1;28450 -1;32606 -1;29744 -1;33212 -1;37051 -1;37089 -1;37125 -1;37204 -1;37220 -1;37245 -1;37315 -2;37393 -2;37439 -1;37494 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08334 B09792.0;18439 B09792.1;19133 B09792.2;20057 B09792.3;20856 B09792.4;25768 B09792.5;26201 B09792.6;28180 B09792.7;30363 B09792.8;25852 B09792.9;26303 B09792.10;30449 B09792.11;30579 B09792.12;30449 B09792.13;30579 B09792.14;36816 B09792.15;36862 B09792.16;28450 B09792.17;32606 B09792.18;29744 B09792.19;33212 B09792.20;37051 B09792.116;37089 B09792.115;37125 B09792.23;37204 B09792.24;37220 B09792.105;37245 B09792.104;37315 B09792.27;37393 B09792.28;37315 B09792.29;37393 B09792.30;37439 B09792.31;37494 B09792.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1380099) 67108864, degreeTerms% "08332 1;08335 -1;18118 -1;19097 -1;24674 -1;26060 -1;25768 -1;26201 -1;28180 -2;30363 -2;20057 -1;20856 -1;30449 -1;30579 -1;36816 -1;36862 -1;27631 -1;32250 -1;34926 -1;37036 -1;37051 -1;37089 -1;37125 -2;37204 -2;29744 -1;33212 -1;37315 -1;37393 -1;37439 -1;37494 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08335 B09792.0;18118 B09792.92;19097 B09792.83;20057 B09792.3;20856 B09792.4;24674 B09792.93;26060 B09792.85;28180 B09792.7;30363 B09792.8;25768 B09792.94;26201 B09792.87;30449 B09792.11;30579 B09792.12;28180 B09792.95;30363 B09792.90;36816 B09792.15;36862 B09792.16;27631 B09792.121;32250 B09792.36;29744 B09792.19;33212 B09792.20;34926 B09792.39;37036 B09792.40;37125 B09792.23;37204 B09792.24;37051 B09792.96;37089 B09792.91;37315 B09792.27;37393 B09792.28;37125 B09792.47;37204 B09792.48;37439 B09792.31;37494 B09792.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3841857) 67108864, degreeTerms% "08332 1;08334 -1;18439 -1;19133 -1;25768 -1;26201 -1;25852 -1;26303 -1;30449 -2;30579 -2;20057 -1;20856 -1;28180 -1;30363 -1;36816 -1;36862 -1;28450 -1;32606 -1;37051 -1;37089 -1;37220 -1;37245 -1;37315 -2;37393 -2;29744 -1;33212 -1;37125 -1;37204 -1;37439 -1;37494 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08334 B09792.0;18439 B09792.1;19133 B09792.2;20057 B09792.3;20856 B09792.4;25768 B09792.5;26201 B09792.6;28180 B09792.7;30363 B09792.8;25852 B09792.9;26303 B09792.10;30449 B09792.11;30579 B09792.12;30449 B09792.13;30579 B09792.14;36816 B09792.15;36862 B09792.16;28450 B09792.17;32606 B09792.18;29744 B09792.19;33212 B09792.20;37051 B09792.116;37089 B09792.115;37125 B09792.23;37204 B09792.24;37220 B09792.105;37245 B09792.104;37315 B09792.27;37393 B09792.28;37315 B09792.29;37393 B09792.30;37439 B09792.31;37494 B09792.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1021663) 33554432, degreeTerms% "08332 1;08333 -1;25981 -1;32075 -1;27631 -2;32250 -2;28450 -2;32606 -2;29744 -2;33212 -2;34926 -1;37036 -1;37051 -2;37089 -2;37125 -2;37204 -2;37220 -1;37245 -1;37315 -2;37393 -2;37439 -1;37494 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08333 B09792.0;25981 B09792.33;32075 B09792.34;27631 B09792.121;32250 B09792.36;28450 B09792.17;32606 B09792.18;29744 B09792.19;33212 B09792.20;27631 B09792.111;32250 B09792.38;34926 B09792.39;37036 B09792.40;37051 B09792.116;37089 B09792.115;37125 B09792.23;37204 B09792.24;28450 B09792.41;32606 B09792.42;37051 B09792.96;37089 B09792.91;37220 B09792.105;37245 B09792.104;37315 B09792.27;37393 B09792.28;29744 B09792.45;33212 B09792.46;37125 B09792.47;37204 B09792.48;37315 B09792.29;37393 B09792.30;37439 B09792.31;37494 B09792.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1230941) 67108864, degreeTerms% "03095 1;03098 -1;08343 -1;10416 -1;10626 -1;11484 -1;11001 -1;13830 -1;13969 -1;14330 -1;11121 -1;14687 -1;14726 -1;15130 -1;11792 -1;15457 -1;15490 -1;15635 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03098 B09792.122;08343 B09792.123;10416 B09792.124;10626 B09792.125;11484 B09792.126;11001 B09792.127;13830 B09792.128;13969 B09792.129;14330 B09792.130;11121 B09792.131;14687 B09792.132;14726 B09792.133;15130 B09792.134;11792 B09792.135;15457 B09792.136;15490 B09792.137;15635 B09792.138"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-701091) 33554432, degreeTerms% "03095 1;03107 -1;06659 -1;10416 -1;08070 -1;11484 -1;10477 -1;13830 -1;11528 -1;14330 -1;12877 -1;14687 -1;14494 -1;15130 -1;14827 -1;15457 -1;15199 -1;15635 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03107 B09792.122;06659 B09792.139;08070 B09792.140;10416 B09792.124;11484 B09792.126;10477 B09792.141;11528 B09792.142;13830 B09792.128;14330 B09792.130;12877 B09792.143;14494 B09792.144;14687 B09792.132;15130 B09792.134;14827 B09792.145;15199 B09792.146;15457 B09792.136;15635 B09792.138"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-358575) 16777216, degreeTerms% "03095 1;03102 -1;06770 -1;10626 -1;08070 -1;11484 -1;10708 -1;13969 -1;11528 -1;14330 -1;13007 -1;14726 -1;14494 -1;15130 -1;14870 -1;15490 -1;15199 -1;15635 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03102 B09792.122;06770 B09792.147;08070 B09792.140;10626 B09792.125;11484 B09792.126;10708 B09792.148;11528 B09792.142;13969 B09792.129;14330 B09792.130;13007 B09792.149;14494 B09792.144;14726 B09792.133;15130 B09792.134;14870 B09792.150;15199 B09792.146;15490 B09792.137;15635 B09792.138"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-895855) 67108864, degreeTerms% "03095 1;03097 -1;08441 -1;11001 -1;10477 -1;13830 -1;10708 -1;13969 -1;11528 -1;14330 -1;11247 -1;11792 -1;14827 -1;15457 -1;14870 -1;15490 -1;15199 -1;15635 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03097 B09792.122;08441 B09792.151;10477 B09792.141;10708 B09792.148;11528 B09792.142;11001 B09792.127;13830 B09792.128;13969 B09792.129;14330 B09792.130;11247 B09792.152;14827 B09792.145;14870 B09792.150;15199 B09792.146;11792 B09792.135;15457 B09792.136;15490 B09792.137;15635 B09792.138"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-983565) 67108864, degreeTerms% "03095 1;03096 -1;09159 -1;11121 -1;12877 -1;14687 -1;13007 -1;14726 -1;14494 -1;15130 -1;11247 -1;11792 -1;14827 -1;15457 -1;14870 -1;15490 -1;15199 -1;15635 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03096 B09792.122;09159 B09792.153;12877 B09792.143;13007 B09792.149;14494 B09792.144;11121 B09792.131;14687 B09792.132;14726 B09792.133;15130 B09792.134;11247 B09792.152;14827 B09792.145;14870 B09792.150;15199 B09792.146;11792 B09792.135;15457 B09792.136;15490 B09792.137;15635 B09792.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (7129) 262144, degreeTerms% "08337 1;08343 -1;17698 -1;19143 -1;19153 -1;20857 -1;19232 -1;26216 -1;26237 -1;30366 -1;19266 -1;26316 -1;26327 -1;30585 -1;20898 -1;30668 -1;30679 -1;36918 -1;32524 -1;32708 -1;32746 -1;33831 -1;35024 -1;37139 -1;37150 -1;37517 -1;35066 -1;37328 -1;37339 -1;37576 -1;35798 -1;37665 -1;37675 -1;37795 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08343 B09792.154;17698 B09792.155;19143 B09792.156;19153 B09792.157;20857 B09792.158;19232 B09792.159;26216 B09792.160;26237 B09792.161;30366 B09792.162;19266 B09792.163;26316 B09792.164;26327 B09792.165;30585 B09792.166;20898 B09792.167;30668 B09792.168;30679 B09792.169;36918 B09792.170;32524 B09792.171;32708 B09792.172;32746 B09792.173;33831 B09792.174;35024 B09792.175;37139 B09792.176;37150 B09792.177;37517 B09792.178;35066 B09792.179;37328 B09792.180;37339 B09792.181;37576 B09792.182;35798 B09792.183;37665 B09792.184;37675 B09792.185;37795 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (411009) 16777216, degreeTerms% "08337 1;08342 -1;18467 -1;19143 -1;20362 -1;20857 -1;25783 -1;26216 -1;28919 -1;30366 -1;25865 -1;26316 -1;30456 -1;30585 -1;30530 -1;30668 -1;36863 -1;36918 -1;28654 -1;32708 -1;29904 -1;33831 -1;37091 -1;37139 -1;37495 -1;37517 -1;37250 -1;37328 -1;37545 -1;37576 -1;37614 -1;37665 -1;37730 -1;37795 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08342 B09792.154;18467 B09792.187;19143 B09792.156;20362 B09792.188;20857 B09792.158;25783 B09792.189;26216 B09792.160;28919 B09792.190;30366 B09792.162;25865 B09792.191;26316 B09792.164;30456 B09792.192;30585 B09792.166;30530 B09792.193;30668 B09792.168;36863 B09792.194;36918 B09792.170;28654 B09792.195;32708 B09792.172;29904 B09792.196;33831 B09792.174;37091 B09792.197;37139 B09792.176;37495 B09792.198;37517 B09792.178;37250 B09792.199;37328 B09792.180;37545 B09792.200;37576 B09792.182;37614 B09792.201;37665 B09792.184;37730 B09792.202;37795 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (412983) 33554432, degreeTerms% "08337 1;08341 -1;18497 -1;19153 -1;20362 -1;20857 -1;25802 -1;26237 -1;28919 -1;30366 -1;25875 -1;26327 -1;30456 -1;30585 -1;30540 -1;30679 -1;36863 -1;36918 -1;28688 -1;32746 -1;29904 -1;33831 -1;37097 -1;37150 -1;37495 -1;37517 -1;37261 -1;37339 -1;37545 -1;37576 -1;37624 -1;37675 -1;37730 -1;37795 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08341 B09792.154;18497 B09792.203;19153 B09792.157;20362 B09792.188;20857 B09792.158;25802 B09792.204;26237 B09792.161;28919 B09792.190;30366 B09792.162;25875 B09792.205;26327 B09792.165;30456 B09792.192;30585 B09792.166;30540 B09792.206;30679 B09792.169;36863 B09792.194;36918 B09792.170;28688 B09792.207;32746 B09792.173;29904 B09792.196;33831 B09792.174;37097 B09792.208;37150 B09792.177;37495 B09792.198;37517 B09792.178;37261 B09792.209;37339 B09792.181;37545 B09792.200;37576 B09792.182;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2575) 8388608, degreeTerms% "08337 1;08340 -1;18846 -1;19232 -1;25783 -1;26216 -1;25802 -1;26237 -1;28919 -1;30366 -1;20830 -1;20898 -1;30530 -1;30668 -1;30540 -1;30679 -1;36863 -1;36918 -1;34916 -1;35024 -1;37091 -1;37139 -1;37097 -1;37150 -1;37495 -1;37517 -1;35699 -1;35798 -1;37614 -1;37665 -1;37624 -1;37675 -1;37730 -1;37795 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08340 B09792.154;18846 B09792.211;19232 B09792.159;25783 B09792.189;26216 B09792.160;25802 B09792.204;26237 B09792.161;28919 B09792.190;30366 B09792.162;20830 B09792.212;20898 B09792.167;30530 B09792.193;30668 B09792.168;30540 B09792.206;30679 B09792.169;36863 B09792.194;36918 B09792.170;34916 B09792.213;35024 B09792.175;37091 B09792.197;37139 B09792.176;37097 B09792.208;37150 B09792.177;37495 B09792.198;37517 B09792.178;35699 B09792.214;35798 B09792.183;37614 B09792.201;37665 B09792.184;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (277185) 67108864, degreeTerms% "08337 1;08339 -1;18865 -1;19266 -1;25865 -1;26316 -1;25875 -1;26327 -1;30456 -1;30585 -1;20830 -1;20898 -1;30530 -1;30668 -1;30540 -1;30679 -1;36863 -1;36918 -1;34940 -1;35066 -1;37250 -1;37328 -1;37261 -1;37339 -1;37545 -1;37576 -1;35699 -1;35798 -1;37614 -1;37665 -1;37624 -1;37675 -1;37730 -1;37795 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08339 B09792.154;18865 B09792.215;19266 B09792.163;25865 B09792.191;26316 B09792.164;25875 B09792.205;26327 B09792.165;30456 B09792.192;30585 B09792.166;20830 B09792.212;20898 B09792.167;30530 B09792.193;30668 B09792.168;30540 B09792.206;30679 B09792.169;36863 B09792.194;36918 B09792.170;34940 B09792.216;35066 B09792.179;37250 B09792.199;37328 B09792.180;37261 B09792.209;37339 B09792.181;37545 B09792.200;37576 B09792.182;35699 B09792.214;35798 B09792.183;37614 B09792.201;37665 B09792.184;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-134425) 8388608, degreeTerms% "08337 1;08338 -1;28074 -1;32524 -1;28654 -1;32708 -1;28688 -1;32746 -1;29904 -1;33831 -1;34916 -1;35024 -1;37091 -1;37139 -1;37097 -1;37150 -1;37495 -1;37517 -1;34940 -1;35066 -1;37250 -1;37328 -1;37261 -1;37339 -1;37545 -1;37576 -1;35699 -1;35798 -1;37614 -1;37665 -1;37624 -1;37675 -1;37730 -1;37795 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08338 B09792.154;28074 B09792.217;32524 B09792.171;28654 B09792.195;32708 B09792.172;28688 B09792.207;32746 B09792.173;29904 B09792.196;33831 B09792.174;34916 B09792.213;35024 B09792.175;37091 B09792.197;37139 B09792.176;37097 B09792.208;37150 B09792.177;37495 B09792.198;37517 B09792.178;34940 B09792.216;35066 B09792.179;37250 B09792.199;37328 B09792.180;37261 B09792.209;37339 B09792.181;37545 B09792.200;37576 B09792.182;35699 B09792.214;35798 B09792.183;37614 B09792.201;37665 B09792.184;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-447705) 16777216, degreeTerms% "03153 1;03156 -1;08349 -1;10444 -2;11503 -1;11007 -1;13857 -2;14348 -1;11127 -1;14694 -2;15156 -1;11798 -1;15470 -2;15655 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03156 B09792.122;08349 B09792.123;10444 B09792.124;10444 B09792.125;11503 B09792.126;11007 B09792.127;13857 B09792.128;13857 B09792.129;14348 B09792.130;11127 B09792.131;14694 B09792.218;14694 B09792.133;15156 B09792.134;11798 B09792.135;15470 B09792.219;15470 B09792.137;15655 B09792.138"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2447393) 67108864, degreeTerms% "03153 1;03160 -1;06686 -1;10444 -1;08088 -1;11503 -1;10519 -1;13857 -1;11548 -1;14348 -1;12911 -1;14694 -1;14510 -1;15156 -1;14845 -1;15470 -1;15211 -1;15655 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03160 B09792.220;06686 B09792.139;08088 B09792.140;10444 B09792.124;11503 B09792.126;10519 B09792.141;11548 B09792.142;13857 B09792.128;14348 B09792.130;12911 B09792.143;14510 B09792.144;14694 B09792.218;15156 B09792.134;14845 B09792.145;15211 B09792.146;15470 B09792.219;15655 B09792.138"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2447393) 67108864, degreeTerms% "03153 1;03160 -1;06686 -1;10444 -1;08088 -1;11503 -1;10519 -1;13857 -1;11548 -1;14348 -1;12911 -1;14694 -1;14510 -1;15156 -1;14845 -1;15470 -1;15211 -1;15655 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-331181) 67108864, degreeTerms% "03153 1;03155 -1;08455 -1;11007 -1;10519 -2;13857 -2;11548 -1;14348 -1;11253 -1;11798 -1;14845 -2;15470 -2;15211 -1;15655 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03155 B09792.122;08455 B09792.151;10519 B09792.141;10519 B09792.148;11548 B09792.142;11007 B09792.127;13857 B09792.128;13857 B09792.129;14348 B09792.130;11253 B09792.152;14845 B09792.145;14845 B09792.150;15211 B09792.146;11798 B09792.135;15470 B09792.219;15470 B09792.137;15655 B09792.138"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-256665) 16777216, degreeTerms% "03153 1;03154 -1;09165 -1;11127 -1;12911 -2;14694 -2;14510 -1;15156 -1;11253 -1;11798 -1;14845 -2;15470 -2;15211 -1;15655 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03154 B09792.122;09165 B09792.153;12911 B09792.143;12911 B09792.149;14510 B09792.144;11127 B09792.131;14694 B09792.218;14694 B09792.133;15156 B09792.134;11253 B09792.152;14845 B09792.145;14845 B09792.150;15211 B09792.146;11798 B09792.135;15470 B09792.219;15470 B09792.137;15655 B09792.138"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (64355) 16777216, degreeTerms% "08344 1;08349 -1;17699 -1;19144 -2;20858 -1;19233 -1;26218 -2;30367 -1;19267 -1;26317 -2;30586 -1;20899 -1;30670 -2;36919 -1;32527 -1;32712 -2;33835 -1;35025 -1;37140 -2;37518 -1;35067 -1;37329 -2;37577 -1;35799 -1;37666 -2;37796 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08349 B09792.154;17699 B09792.155;19144 B09792.156;19144 B09792.157;20858 B09792.158;19233 B09792.159;26218 B09792.160;26218 B09792.161;30367 B09792.162;19267 B09792.163;26317 B09792.164;26317 B09792.165;30586 B09792.166;20899 B09792.167;30670 B09792.168;30670 B09792.169;36919 B09792.170;32527 B09792.171;32712 B09792.172;32712 B09792.173;33835 B09792.174;35025 B09792.175;37140 B09792.176;37140 B09792.177;37518 B09792.178;35067 B09792.179;37329 B09792.180;37329 B09792.181;37577 B09792.182;35799 B09792.183;37666 B09792.184;37666 B09792.185;37796 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-193955) 33554432, degreeTerms% "08344 1;08348 -1;18471 -1;19144 -1;20365 -1;20858 -1;25785 -1;26218 -1;28923 -1;30367 -1;25866 -1;26317 -1;30457 -1;30586 -1;30531 -1;30670 -1;36864 -1;36919 -1;28658 -1;32712 -1;29908 -1;33835 -1;37092 -1;37140 -1;37496 -1;37518 -1;37251 -1;37329 -1;37546 -1;37577 -1;37615 -1;37666 -1;37731 -1;37796 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08348 B09792.221;18471 B09792.187;19144 B09792.156;20365 B09792.188;20858 B09792.158;25785 B09792.189;26218 B09792.160;28923 B09792.190;30367 B09792.162;25866 B09792.191;26317 B09792.164;30457 B09792.192;30586 B09792.166;30531 B09792.193;30670 B09792.168;36864 B09792.194;36919 B09792.170;28658 B09792.195;32712 B09792.172;29908 B09792.196;33835 B09792.174;37092 B09792.222;37140 B09792.176;37496 B09792.223;37518 B09792.178;37251 B09792.199;37329 B09792.180;37546 B09792.200;37577 B09792.182;37615 B09792.201;37666 B09792.184;37731 B09792.202;37796 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-193955) 33554432, degreeTerms% "08344 1;08348 -1;18471 -1;19144 -1;20365 -1;20858 -1;25785 -1;26218 -1;28923 -1;30367 -1;25866 -1;26317 -1;30457 -1;30586 -1;30531 -1;30670 -1;36864 -1;36919 -1;28658 -1;32712 -1;29908 -1;33835 -1;37092 -1;37140 -1;37496 -1;37518 -1;37251 -1;37329 -1;37546 -1;37577 -1;37615 -1;37666 -1;37731 -1;37796 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-142597) 67108864, degreeTerms% "08344 1;08347 -1;18847 -1;19233 -1;25785 -2;26218 -2;28923 -1;30367 -1;20831 -1;20899 -1;30531 -2;30670 -2;36864 -1;36919 -1;34917 -1;35025 -1;37092 -2;37140 -2;37496 -1;37518 -1;35700 -1;35799 -1;37615 -2;37666 -2;37731 -1;37796 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08347 B09792.154;18847 B09792.211;19233 B09792.159;25785 B09792.189;26218 B09792.160;25785 B09792.204;26218 B09792.161;28923 B09792.190;30367 B09792.162;20831 B09792.212;20899 B09792.167;30531 B09792.193;30670 B09792.168;30531 B09792.206;30670 B09792.169;36864 B09792.194;36919 B09792.170;34917 B09792.213;35025 B09792.175;37092 B09792.222;37140 B09792.176;37092 B09792.208;37140 B09792.177;37496 B09792.223;37518 B09792.178;35700 B09792.214;35799 B09792.183;37615 B09792.201;37666 B09792.184;37615 B09792.210;37666 B09792.185;37731 B09792.202;37796 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1205403) 67108864, degreeTerms% "08344 1;08346 -1;18866 -1;19267 -1;25866 -2;26317 -2;30457 -1;30586 -1;20831 -1;20899 -1;30531 -2;30670 -2;36864 -1;36919 -1;34941 -1;35067 -1;37251 -2;37329 -2;37546 -1;37577 -1;35700 -1;35799 -1;37615 -2;37666 -2;37731 -1;37796 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08346 B09792.154;18866 B09792.215;19267 B09792.163;25866 B09792.191;26317 B09792.164;25866 B09792.205;26317 B09792.165;30457 B09792.192;30586 B09792.166;20831 B09792.212;20899 B09792.167;30531 B09792.193;30670 B09792.168;30531 B09792.206;30670 B09792.169;36864 B09792.194;36919 B09792.170;34941 B09792.216;35067 B09792.179;37251 B09792.199;37329 B09792.180;37251 B09792.209;37329 B09792.181;37546 B09792.200;37577 B09792.182;35700 B09792.214;35799 B09792.183;37615 B09792.201;37666 B09792.184;37615 B09792.210;37666 B09792.185;37731 B09792.202;37796 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1070209) 67108864, degreeTerms% "08344 1;08345 -1;28077 -1;32527 -1;28658 -2;32712 -2;29908 -1;33835 -1;34917 -1;35025 -1;37092 -2;37140 -2;37496 -1;37518 -1;34941 -1;35067 -1;37251 -2;37329 -2;37546 -1;37577 -1;35700 -1;35799 -1;37615 -2;37666 -2;37731 -1;37796 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08345 B09792.154;28077 B09792.217;32527 B09792.171;28658 B09792.195;32712 B09792.172;28658 B09792.207;32712 B09792.173;29908 B09792.196;33835 B09792.174;34917 B09792.213;35025 B09792.175;37092 B09792.222;37140 B09792.176;37092 B09792.208;37140 B09792.177;37496 B09792.223;37518 B09792.178;34941 B09792.216;35067 B09792.179;37251 B09792.199;37329 B09792.180;37251 B09792.209;37329 B09792.181;37546 B09792.200;37577 B09792.182;35700 B09792.214;35799 B09792.183;37615 B09792.201;37666 B09792.184;37615 B09792.210;37666 B09792.185;37731 B09792.202;37796 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-244497) 16777216, degreeTerms% "03203 1;03206 -1;08356 -1;10451 -1;10633 -1;11522 -1;10982 -1;13878 -1;13989 -1;14365 -1;11088 -1;14701 -1;14733 -1;15187 -1;11781 -1;15433 -1;15439 -1;15673 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03206 B09792.122;08356 B09792.123;10451 B09792.124;10633 B09792.125;11522 B09792.126;10982 B09792.127;13878 B09792.128;13989 B09792.129;14365 B09792.130;11088 B09792.131;14701 B09792.218;14733 B09792.133;15187 B09792.134;11781 B09792.135;15433 B09792.219;15439 B09792.137;15673 B09792.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1014035) 67108864, degreeTerms% "03203 1;03215 -1;06707 -1;10451 -1;08104 -1;11522 -1;10505 -1;13878 -1;11566 -1;14365 -1;12925 -1;14701 -1;14523 -1;15187 -1;14796 -1;15433 -1;15235 -1;15673 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03215 B09792.122;06707 B09792.139;08104 B09792.140;10451 B09792.124;11522 B09792.126;10505 B09792.141;11566 B09792.142;13878 B09792.128;14365 B09792.130;12925 B09792.143;14523 B09792.144;14701 B09792.218;15187 B09792.134;14796 B09792.224;15235 B09792.146;15433 B09792.219;15673 B09792.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1083881) 67108864, degreeTerms% "03203 1;03210 -1;06790 -1;10633 -1;08104 -1;11522 -1;10673 -1;13989 -1;11566 -1;14365 -1;13020 -1;14733 -1;14523 -1;15187 -1;14821 -1;15439 -1;15235 -1;15673 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03210 B09792.122;06790 B09792.147;08104 B09792.140;10633 B09792.125;11522 B09792.126;10673 B09792.148;11566 B09792.142;13989 B09792.129;14365 B09792.130;13020 B09792.149;14523 B09792.144;14733 B09792.133;15187 B09792.134;14821 B09792.225;15235 B09792.146;15439 B09792.137;15673 B09792.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5485) 2097152, degreeTerms% "03203 1;03205 -1;08407 -1;10982 -1;10505 -1;13878 -1;10673 -1;13989 -1;11566 -1;14365 -1;11112 -1;11781 -1;14796 -1;15433 -1;14821 -1;15439 -1;15235 -1;15673 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03205 B09792.122;08407 B09792.151;10505 B09792.141;10673 B09792.148;11566 B09792.142;10982 B09792.127;13878 B09792.128;13989 B09792.129;14365 B09792.130;11112 B09792.152;14796 B09792.224;14821 B09792.225;15235 B09792.146;11781 B09792.135;15433 B09792.219;15439 B09792.137;15673 B09792.138"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-626375) 67108864, degreeTerms% "03203 1;03204 -1;09152 -1;11088 -1;12925 -1;14701 -1;13020 -1;14733 -1;14523 -1;15187 -1;11112 -1;11781 -1;14796 -1;15433 -1;14821 -1;15439 -1;15235 -1;15673 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03204 B09792.122;09152 B09792.153;12925 B09792.143;13020 B09792.149;14523 B09792.144;11088 B09792.131;14701 B09792.218;14733 B09792.133;15187 B09792.134;11112 B09792.152;14796 B09792.224;14821 B09792.225;15235 B09792.146;11781 B09792.135;15433 B09792.219;15439 B09792.137;15673 B09792.138"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2207377) 67108864, degreeTerms% "08350 1;08356 -1;17700 -1;19145 -1;19154 -1;20859 -1;19226 -1;26217 -1;26228 -1;30368 -1;19260 -1;26318 -1;26328 -1;30588 -1;20894 -1;30660 -1;30661 -1;36920 -1;32531 -1;32717 -1;32751 -1;33841 -1;35006 -1;37141 -1;37151 -1;37519 -1;35048 -1;37330 -1;37340 -1;37578 -1;35777 -1;37654 -1;37655 -1;37797 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08356 B09792.154;17700 B09792.155;19145 B09792.156;19154 B09792.157;20859 B09792.158;19226 B09792.159;26217 B09792.160;26228 B09792.161;30368 B09792.162;19260 B09792.163;26318 B09792.164;26328 B09792.165;30588 B09792.166;20894 B09792.167;30660 B09792.168;30661 B09792.169;36920 B09792.170;32531 B09792.171;32717 B09792.172;32751 B09792.173;33841 B09792.174;35006 B09792.175;37141 B09792.176;37151 B09792.177;37519 B09792.178;35048 B09792.179;37330 B09792.180;37340 B09792.181;37578 B09792.182;35777 B09792.183;37654 B09792.184;37655 B09792.185;37797 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1708443) 67108864, degreeTerms% "08350 1;08355 -1;18472 -1;19145 -1;20368 -1;20859 -1;25784 -1;26217 -1;28927 -1;30368 -1;25867 -1;26318 -1;30458 -1;30588 -1;30520 -1;30660 -1;36865 -1;36920 -1;28663 -1;32717 -1;29913 -1;33841 -1;37093 -1;37141 -1;37497 -1;37519 -1;37252 -1;37330 -1;37547 -1;37578 -1;37603 -1;37654 -1;37732 -1;37797 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08355 B09792.154;18472 B09792.187;19145 B09792.156;20368 B09792.188;20859 B09792.158;25784 B09792.189;26217 B09792.160;28927 B09792.190;30368 B09792.162;25867 B09792.191;26318 B09792.164;30458 B09792.192;30588 B09792.166;30520 B09792.193;30660 B09792.168;36865 B09792.194;36920 B09792.170;28663 B09792.195;32717 B09792.172;29913 B09792.196;33841 B09792.174;37093 B09792.222;37141 B09792.176;37497 B09792.223;37519 B09792.178;37252 B09792.199;37330 B09792.180;37547 B09792.200;37578 B09792.182;37603 B09792.201;37654 B09792.184;37732 B09792.202;37797 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1306471) 67108864, degreeTerms% "08350 1;08354 -1;18498 -1;19154 -1;20368 -1;20859 -1;25794 -1;26228 -1;28927 -1;30368 -1;25876 -1;26328 -1;30458 -1;30588 -1;30521 -1;30661 -1;36865 -1;36920 -1;28693 -1;32751 -1;29913 -1;33841 -1;37098 -1;37151 -1;37497 -1;37519 -1;37262 -1;37340 -1;37547 -1;37578 -1;37604 -1;37655 -1;37732 -1;37797 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08354 B09792.154;18498 B09792.203;19154 B09792.157;20368 B09792.188;20859 B09792.158;25794 B09792.204;26228 B09792.161;28927 B09792.190;30368 B09792.162;25876 B09792.205;26328 B09792.165;30458 B09792.192;30588 B09792.166;30521 B09792.206;30661 B09792.169;36865 B09792.194;36920 B09792.170;28693 B09792.207;32751 B09792.173;29913 B09792.196;33841 B09792.174;37098 B09792.208;37151 B09792.177;37497 B09792.223;37519 B09792.178;37262 B09792.209;37340 B09792.181;37547 B09792.200;37578 B09792.182;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-824121) 67108864, degreeTerms% "08350 1;08353 -1;18843 -1;19226 -1;25784 -1;26217 -1;25794 -1;26228 -1;28927 -1;30368 -1;20824 -1;20894 -1;30520 -1;30660 -1;30521 -1;30661 -1;36865 -1;36920 -1;34907 -1;35006 -1;37093 -1;37141 -1;37098 -1;37151 -1;37497 -1;37519 -1;35686 -1;35777 -1;37603 -1;37654 -1;37604 -1;37655 -1;37732 -1;37797 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08353 B09792.154;18843 B09792.211;19226 B09792.159;25784 B09792.189;26217 B09792.160;25794 B09792.204;26228 B09792.161;28927 B09792.190;30368 B09792.162;20824 B09792.212;20894 B09792.167;30520 B09792.193;30660 B09792.168;30521 B09792.206;30661 B09792.169;36865 B09792.194;36920 B09792.170;34907 B09792.213;35006 B09792.175;37093 B09792.222;37141 B09792.176;37098 B09792.208;37151 B09792.177;37497 B09792.223;37519 B09792.178;35686 B09792.214;35777 B09792.183;37603 B09792.201;37654 B09792.184;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-646233) 33554432, degreeTerms% "08350 1;08352 -1;18860 -1;19260 -1;25867 -1;26318 -1;25876 -1;26328 -1;30458 -1;30588 -1;20824 -1;20894 -1;30520 -1;30660 -1;30521 -1;30661 -1;36865 -1;36920 -1;34929 -1;35048 -1;37252 -1;37330 -1;37262 -1;37340 -1;37547 -1;37578 -1;35686 -1;35777 -1;37603 -1;37654 -1;37604 -1;37655 -1;37732 -1;37797 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08352 B09792.154;18860 B09792.215;19260 B09792.163;25867 B09792.191;26318 B09792.164;25876 B09792.205;26328 B09792.165;30458 B09792.192;30588 B09792.166;20824 B09792.212;20894 B09792.167;30520 B09792.193;30660 B09792.168;30521 B09792.206;30661 B09792.169;36865 B09792.194;36920 B09792.170;34929 B09792.216;35048 B09792.179;37252 B09792.199;37330 B09792.180;37262 B09792.209;37340 B09792.181;37547 B09792.200;37578 B09792.182;35686 B09792.214;35777 B09792.183;37603 B09792.201;37654 B09792.184;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-255867) 33554432, degreeTerms% "08350 1;08351 -1;28082 -1;32531 -1;28663 -1;32717 -1;28693 -1;32751 -1;29913 -1;33841 -1;34907 -1;35006 -1;37093 -1;37141 -1;37098 -1;37151 -1;37497 -1;37519 -1;34929 -1;35048 -1;37252 -1;37330 -1;37262 -1;37340 -1;37547 -1;37578 -1;35686 -1;35777 -1;37603 -1;37654 -1;37604 -1;37655 -1;37732 -1;37797 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08351 B09792.154;28082 B09792.217;32531 B09792.171;28663 B09792.195;32717 B09792.172;28693 B09792.207;32751 B09792.173;29913 B09792.196;33841 B09792.174;34907 B09792.213;35006 B09792.175;37093 B09792.222;37141 B09792.176;37098 B09792.208;37151 B09792.177;37497 B09792.223;37519 B09792.178;34929 B09792.216;35048 B09792.179;37252 B09792.199;37330 B09792.180;37262 B09792.209;37340 B09792.181;37547 B09792.200;37578 B09792.182;35686 B09792.214;35777 B09792.183;37603 B09792.201;37654 B09792.184;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (499955) 33554432, degreeTerms% "08357 1;08363 -1;17701 -1;19147 -1;19156 -1;20860 -1;19235 -1;26220 -1;26239 -1;30369 -1;19269 -1;26320 -1;26330 -1;30589 -1;20900 -1;30671 -1;30680 -1;36921 -1;32530 -1;32716 -1;32750 -1;33840 -1;35019 -1;37142 -1;37152 -1;37520 -1;35061 -1;37331 -1;37341 -1;37579 -1;35792 -1;37667 -1;37676 -1;37798 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08363 B09792.154;17701 B09792.155;19147 B09792.156;19156 B09792.157;20860 B09792.158;19235 B09792.159;26220 B09792.160;26239 B09792.161;30369 B09792.162;19269 B09792.163;26320 B09792.164;26330 B09792.165;30589 B09792.166;20900 B09792.167;30671 B09792.168;30680 B09792.169;36921 B09792.170;32530 B09792.171;32716 B09792.172;32750 B09792.173;33840 B09792.174;35019 B09792.175;37142 B09792.176;37152 B09792.177;37520 B09792.178;35061 B09792.179;37331 B09792.180;37341 B09792.181;37579 B09792.182;35792 B09792.183;37667 B09792.184;37676 B09792.185;37798 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-442361) 16777216, degreeTerms% "08357 1;08362 -1;18473 -1;19147 -1;20369 -1;20860 -1;25786 -1;26220 -1;28928 -1;30369 -1;25868 -1;26320 -1;30459 -1;30589 -1;30532 -1;30671 -1;36866 -1;36921 -1;28661 -1;32716 -1;29912 -1;33840 -1;37094 -1;37142 -1;37498 -1;37520 -1;37253 -1;37331 -1;37548 -1;37579 -1;37616 -1;37667 -1;37733 -1;37798 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08362 B09792.154;18473 B09792.187;19147 B09792.156;20369 B09792.188;20860 B09792.158;25786 B09792.189;26220 B09792.160;28928 B09792.190;30369 B09792.162;25868 B09792.191;26320 B09792.164;30459 B09792.192;30589 B09792.166;30532 B09792.193;30671 B09792.168;36866 B09792.194;36921 B09792.170;28661 B09792.195;32716 B09792.172;29912 B09792.196;33840 B09792.174;37094 B09792.222;37142 B09792.176;37498 B09792.223;37520 B09792.178;37253 B09792.199;37331 B09792.180;37548 B09792.200;37579 B09792.182;37616 B09792.201;37667 B09792.184;37733 B09792.202;37798 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (85457) 33554432, degreeTerms% "08357 1;08361 -1;18499 -1;19156 -1;20369 -1;20860 -1;25803 -1;26239 -1;28928 -1;30369 -1;25877 -1;26330 -1;30459 -1;30589 -1;30541 -1;30680 -1;36866 -1;36921 -1;28691 -1;32750 -1;29912 -1;33840 -1;37099 -1;37152 -1;37498 -1;37520 -1;37263 -1;37341 -1;37548 -1;37579 -1;37625 -1;37676 -1;37733 -1;37798 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08361 B09792.154;18499 B09792.203;19156 B09792.157;20369 B09792.188;20860 B09792.158;25803 B09792.204;26239 B09792.161;28928 B09792.190;30369 B09792.162;25877 B09792.205;26330 B09792.165;30459 B09792.192;30589 B09792.166;30541 B09792.206;30680 B09792.169;36866 B09792.194;36921 B09792.170;28691 B09792.207;32750 B09792.173;29912 B09792.196;33840 B09792.174;37099 B09792.208;37152 B09792.177;37498 B09792.223;37520 B09792.178;37263 B09792.209;37341 B09792.181;37548 B09792.200;37579 B09792.182;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2731967) 67108864, degreeTerms% "08357 1;08360 -1;18848 -1;19235 -1;25786 -1;26220 -1;25803 -1;26239 -1;28928 -1;30369 -1;20832 -1;20900 -1;30532 -1;30671 -1;30541 -1;30680 -1;36866 -1;36921 -1;34911 -1;35019 -1;37094 -1;37142 -1;37099 -1;37152 -1;37498 -1;37520 -1;35693 -1;35792 -1;37616 -1;37667 -1;37625 -1;37676 -1;37733 -1;37798 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08360 B09792.154;18848 B09792.211;19235 B09792.159;25786 B09792.189;26220 B09792.160;25803 B09792.204;26239 B09792.161;28928 B09792.190;30369 B09792.162;20832 B09792.212;20900 B09792.167;30532 B09792.193;30671 B09792.168;30541 B09792.206;30680 B09792.169;36866 B09792.194;36921 B09792.170;34911 B09792.213;35019 B09792.175;37094 B09792.222;37142 B09792.176;37099 B09792.208;37152 B09792.177;37498 B09792.223;37520 B09792.178;35693 B09792.214;35792 B09792.183;37616 B09792.201;37667 B09792.184;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3935321) 67108864, degreeTerms% "08357 1;08359 -1;18867 -1;19269 -1;25868 -1;26320 -1;25877 -1;26330 -1;30459 -1;30589 -1;20832 -1;20900 -1;30532 -1;30671 -1;30541 -1;30680 -1;36866 -1;36921 -1;34935 -1;35061 -1;37253 -1;37331 -1;37263 -1;37341 -1;37548 -1;37579 -1;35693 -1;35792 -1;37616 -1;37667 -1;37625 -1;37676 -1;37733 -1;37798 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08359 B09792.154;18867 B09792.215;19269 B09792.163;25868 B09792.191;26320 B09792.164;25877 B09792.205;26330 B09792.165;30459 B09792.192;30589 B09792.166;20832 B09792.212;20900 B09792.167;30532 B09792.193;30671 B09792.168;30541 B09792.206;30680 B09792.169;36866 B09792.194;36921 B09792.170;34935 B09792.216;35061 B09792.179;37253 B09792.199;37331 B09792.180;37263 B09792.209;37341 B09792.181;37548 B09792.200;37579 B09792.182;35693 B09792.214;35792 B09792.183;37616 B09792.201;37667 B09792.184;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-43007) 1048576, degreeTerms% "08357 1;08358 -1;28080 -1;32530 -1;28661 -1;32716 -1;28691 -1;32750 -1;29912 -1;33840 -1;34911 -1;35019 -1;37094 -1;37142 -1;37099 -1;37152 -1;37498 -1;37520 -1;34935 -1;35061 -1;37253 -1;37331 -1;37263 -1;37341 -1;37548 -1;37579 -1;35693 -1;35792 -1;37616 -1;37667 -1;37625 -1;37676 -1;37733 -1;37798 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08358 B09792.154;28080 B09792.217;32530 B09792.171;28661 B09792.195;32716 B09792.172;28691 B09792.207;32750 B09792.173;29912 B09792.196;33840 B09792.174;34911 B09792.213;35019 B09792.175;37094 B09792.222;37142 B09792.176;37099 B09792.208;37152 B09792.177;37498 B09792.223;37520 B09792.178;34935 B09792.216;35061 B09792.179;37253 B09792.199;37331 B09792.180;37263 B09792.209;37341 B09792.181;37548 B09792.200;37579 B09792.182;35693 B09792.214;35792 B09792.183;37616 B09792.201;37667 B09792.184;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (499035) 67108864, degreeTerms% "03113 1;03115 -1;08370 -1;10423 -1;10647 -1;11491 -1;11020 -1;13836 -1;13975 -1;14336 -1;11162 -1;14707 -1;14779 -1;15149 -1;11803 -1;15460 -1;15495 -1;15641 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03115 B09792.122;08370 B09792.151;10423 B09792.141;10647 B09792.148;11491 B09792.142;11020 B09792.127;13836 B09792.128;13975 B09792.129;14336 B09792.130;11162 B09792.152;14707 B09792.145;14779 B09792.225;15149 B09792.226;11803 B09792.135;15460 B09792.136;15495 B09792.137;15641 B09792.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (706765) 67108864, degreeTerms% "03113 1;03123 -1;06665 -1;10423 -1;08075 -1;11491 -1;10421 -1;13836 -1;11490 -1;14336 -1;12883 -1;14707 -1;14503 -1;15149 -1;14703 -1;15460 -1;15146 -1;15641 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03123 B09792.122;06665 B09792.139;08075 B09792.140;10421 B09792.124;11490 B09792.126;10423 B09792.141;11491 B09792.142;13836 B09792.128;14336 B09792.130;12883 B09792.143;14503 B09792.144;14703 B09792.132;15146 B09792.134;14707 B09792.145;15149 B09792.226;15460 B09792.136;15641 B09792.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (331507) 33554432, degreeTerms% "03113 1;03119 -1;06776 -1;10647 -1;08075 -1;11491 -1;10645 -1;13975 -1;11490 -1;14336 -1;13013 -1;14779 -1;14503 -1;15149 -1;14775 -1;15495 -1;15146 -1;15641 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03119 B09792.122;06776 B09792.147;08075 B09792.140;10645 B09792.125;11490 B09792.126;10647 B09792.148;11491 B09792.142;13975 B09792.129;14336 B09792.130;13013 B09792.149;14503 B09792.144;14775 B09792.133;15146 B09792.134;14779 B09792.225;15149 B09792.226;15495 B09792.137;15641 B09792.138"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1131287) 67108864, degreeTerms% "03113 1;03116 -1;08367 -1;11020 -1;10421 -1;13836 -1;10645 -1;13975 -1;11490 -1;14336 -1;11160 -1;11803 -1;14703 -1;15460 -1;14775 -1;15495 -1;15146 -1;15641 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03116 B09792.122;08367 B09792.123;10421 B09792.124;10645 B09792.125;11490 B09792.126;11020 B09792.127;13836 B09792.128;13975 B09792.129;14336 B09792.130;11160 B09792.131;14703 B09792.132;14775 B09792.133;15146 B09792.134;11803 B09792.135;15460 B09792.136;15495 B09792.137;15641 B09792.138"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-654003) 33554432, degreeTerms% "03113 1;03114 -1;09171 -1;11162 -1;12883 -1;14707 -1;13013 -1;14779 -1;14503 -1;15149 -1;11160 -1;11803 -1;14703 -1;15460 -1;14775 -1;15495 -1;15146 -1;15641 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03114 B09792.122;09171 B09792.153;12883 B09792.143;13013 B09792.149;14503 B09792.144;11160 B09792.131;14703 B09792.132;14775 B09792.133;15146 B09792.134;11162 B09792.152;14707 B09792.145;14779 B09792.225;15149 B09792.226;11803 B09792.135;15460 B09792.136;15495 B09792.137;15641 B09792.138"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-832701) 16777216, degreeTerms% "08364 1;08370 -1;17702 -1;19148 -1;19160 -1;20861 -1;19236 -1;26221 -1;26243 -1;30370 -1;19273 -1;26322 -1;26336 -1;30592 -1;20901 -1;30672 -1;30682 -1;36926 -1;32525 -1;32710 -1;32747 -1;33833 -1;35027 -1;37146 -1;37158 -1;37525 -1;35071 -1;37336 -1;37348 -1;37585 -1;35801 -1;37671 -1;37680 -1;37799 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08370 B09792.154;17702 B09792.155;19148 B09792.156;19160 B09792.157;20861 B09792.158;19236 B09792.159;26221 B09792.160;26243 B09792.161;30370 B09792.162;19273 B09792.163;26322 B09792.164;26336 B09792.165;30592 B09792.166;20901 B09792.167;30672 B09792.168;30682 B09792.169;36926 B09792.170;32525 B09792.171;32710 B09792.172;32747 B09792.173;33833 B09792.174;35027 B09792.175;37146 B09792.176;37158 B09792.177;37525 B09792.178;35071 B09792.179;37336 B09792.180;37348 B09792.181;37585 B09792.182;35801 B09792.183;37671 B09792.184;37680 B09792.185;37799 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1471213) 67108864, degreeTerms% "08364 1;08369 -1;18468 -1;19148 -1;20363 -1;20861 -1;25787 -1;26221 -1;28920 -1;30370 -1;25870 -1;26322 -1;30461 -1;30592 -1;30533 -1;30672 -1;36871 -1;36926 -1;28655 -1;32710 -1;29906 -1;33833 -1;37093 -1;37146 -1;37497 -1;37525 -1;37258 -1;37336 -1;37554 -1;37585 -1;37620 -1;37671 -1;37734 -1;37799 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08369 B09792.154;18468 B09792.187;19148 B09792.156;20363 B09792.188;20861 B09792.158;25787 B09792.189;26221 B09792.160;28920 B09792.190;30370 B09792.162;25870 B09792.191;26322 B09792.164;30461 B09792.192;30592 B09792.166;30533 B09792.193;30672 B09792.168;36871 B09792.194;36926 B09792.170;28655 B09792.195;32710 B09792.172;29906 B09792.196;33833 B09792.174;37093 B09792.197;37146 B09792.176;37497 B09792.198;37525 B09792.178;37258 B09792.199;37336 B09792.180;37554 B09792.200;37585 B09792.182;37620 B09792.201;37671 B09792.184;37734 B09792.202;37799 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-334437) 16777216, degreeTerms% "08364 1;08368 -1;18500 -1;19160 -1;20363 -1;20861 -1;25807 -1;26243 -1;28920 -1;30370 -1;25883 -1;26336 -1;30461 -1;30592 -1;30544 -1;30682 -1;36871 -1;36926 -1;28689 -1;32747 -1;29906 -1;33833 -1;37105 -1;37158 -1;37497 -1;37525 -1;37270 -1;37348 -1;37554 -1;37585 -1;37629 -1;37680 -1;37734 -1;37799 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08368 B09792.154;18500 B09792.203;19160 B09792.157;20363 B09792.188;20861 B09792.158;25807 B09792.204;26243 B09792.161;28920 B09792.190;30370 B09792.162;25883 B09792.205;26336 B09792.165;30461 B09792.192;30592 B09792.166;30544 B09792.206;30682 B09792.169;36871 B09792.194;36926 B09792.170;28689 B09792.207;32747 B09792.173;29906 B09792.196;33833 B09792.174;37105 B09792.208;37158 B09792.177;37497 B09792.198;37525 B09792.178;37270 B09792.209;37348 B09792.181;37554 B09792.200;37585 B09792.182;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1902667) 16777216, degreeTerms% "08364 1;08367 -1;18849 -1;19236 -1;25787 -1;26221 -1;25807 -1;26243 -1;28920 -1;30370 -1;20833 -1;20901 -1;30533 -1;30672 -1;30544 -1;30682 -1;36871 -1;36926 -1;34918 -1;35027 -1;37093 -1;37146 -1;37105 -1;37158 -1;37497 -1;37525 -1;35702 -1;35801 -1;37620 -1;37671 -1;37629 -1;37680 -1;37734 -1;37799 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08367 B09792.154;18849 B09792.211;19236 B09792.159;25787 B09792.189;26221 B09792.160;25807 B09792.204;26243 B09792.161;28920 B09792.190;30370 B09792.162;20833 B09792.212;20901 B09792.167;30533 B09792.193;30672 B09792.168;30544 B09792.206;30682 B09792.169;36871 B09792.194;36926 B09792.170;34918 B09792.213;35027 B09792.175;37093 B09792.197;37146 B09792.176;37105 B09792.208;37158 B09792.177;37497 B09792.198;37525 B09792.178;35702 B09792.214;35801 B09792.183;37620 B09792.201;37671 B09792.184;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2844943) 67108864, degreeTerms% "08364 1;08366 -1;18871 -1;19273 -1;25870 -1;26322 -1;25883 -1;26336 -1;30461 -1;30592 -1;20833 -1;20901 -1;30533 -1;30672 -1;30544 -1;30682 -1;36871 -1;36926 -1;34945 -1;35071 -1;37258 -1;37336 -1;37270 -1;37348 -1;37554 -1;37585 -1;35702 -1;35801 -1;37620 -1;37671 -1;37629 -1;37680 -1;37734 -1;37799 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08366 B09792.154;18871 B09792.215;19273 B09792.163;25870 B09792.191;26322 B09792.164;25883 B09792.205;26336 B09792.165;30461 B09792.192;30592 B09792.166;20833 B09792.212;20901 B09792.167;30533 B09792.193;30672 B09792.168;30544 B09792.206;30682 B09792.169;36871 B09792.194;36926 B09792.170;34945 B09792.216;35071 B09792.179;37258 B09792.199;37336 B09792.180;37270 B09792.209;37348 B09792.181;37554 B09792.200;37585 B09792.182;35702 B09792.214;35801 B09792.183;37620 B09792.201;37671 B09792.184;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (55033) 33554432, degreeTerms% "08364 1;08365 -1;28075 -1;32525 -1;28655 -1;32710 -1;28689 -1;32747 -1;29906 -1;33833 -1;34918 -1;35027 -1;37093 -1;37146 -1;37105 -1;37158 -1;37497 -1;37525 -1;34945 -1;35071 -1;37258 -1;37336 -1;37270 -1;37348 -1;37554 -1;37585 -1;35702 -1;35801 -1;37620 -1;37671 -1;37629 -1;37680 -1;37734 -1;37799 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08365 B09792.154;28075 B09792.217;32525 B09792.171;28655 B09792.195;32710 B09792.172;28689 B09792.207;32747 B09792.173;29906 B09792.196;33833 B09792.174;34918 B09792.213;35027 B09792.175;37093 B09792.197;37146 B09792.176;37105 B09792.208;37158 B09792.177;37497 B09792.198;37525 B09792.178;34945 B09792.216;35071 B09792.179;37258 B09792.199;37336 B09792.180;37270 B09792.209;37348 B09792.181;37554 B09792.200;37585 B09792.182;35702 B09792.214;35801 B09792.183;37620 B09792.201;37671 B09792.184;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-753249) 33554432, degreeTerms% "03132 1;03135 -1;08377 -1;10430 -1;10654 -1;11497 -1;11039 -1;13850 -1;13982 -1;14342 -1;11141 -1;14693 -1;14765 -1;15142 -1;11814 -1;15467 -1;15505 -1;15648 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03135 B09792.122;08377 B09792.123;10430 B09792.124;10654 B09792.125;11497 B09792.126;11039 B09792.127;13850 B09792.128;13982 B09792.129;14342 B09792.130;11141 B09792.131;14693 B09792.132;14765 B09792.133;15142 B09792.134;11814 B09792.135;15467 B09792.136;15505 B09792.137;15648 B09792.138"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-846533) 33554432, degreeTerms% "03132 1;03144 -1;06672 -1;10430 -1;08082 -1;11497 -1;10484 -1;13850 -1;11541 -1;14342 -1;12839 -1;14693 -1;14499 -1;15142 -1;14735 -1;15467 -1;15205 -1;15648 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03144 B09792.122;06672 B09792.139;08082 B09792.140;10430 B09792.124;11497 B09792.126;10484 B09792.141;11541 B09792.142;13850 B09792.128;14342 B09792.130;12839 B09792.143;14499 B09792.227;14693 B09792.132;15142 B09792.134;14735 B09792.145;15205 B09792.226;15467 B09792.136;15648 B09792.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1443735) 67108864, degreeTerms% "03132 1;03139 -1;06783 -1;10654 -1;08082 -1;11497 -1;10715 -1;13982 -1;11541 -1;14342 -1;12975 -1;14765 -1;14499 -1;15142 -1;14863 -1;15505 -1;15205 -1;15648 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03139 B09792.122;06783 B09792.147;08082 B09792.140;10654 B09792.125;11497 B09792.126;10715 B09792.148;11541 B09792.142;13982 B09792.129;14342 B09792.130;12975 B09792.149;14499 B09792.227;14765 B09792.133;15142 B09792.134;14863 B09792.150;15205 B09792.226;15505 B09792.137;15648 B09792.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3815845) 67108864, degreeTerms% "03132 1;03134 -1;08448 -1;11039 -1;10484 -1;13850 -1;10715 -1;13982 -1;11541 -1;14342 -1;11220 -1;11814 -1;14735 -1;15467 -1;14863 -1;15505 -1;15205 -1;15648 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03134 B09792.122;08448 B09792.151;10484 B09792.141;10715 B09792.148;11541 B09792.142;11039 B09792.127;13850 B09792.128;13982 B09792.129;14342 B09792.130;11220 B09792.152;14735 B09792.145;14863 B09792.150;15205 B09792.226;11814 B09792.135;15467 B09792.136;15505 B09792.137;15648 B09792.138"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-364301) 67108864, degreeTerms% "03132 1;03133 -1;09116 -1;11141 -1;12839 -1;14693 -1;12975 -1;14765 -1;14499 -1;15142 -1;11220 -1;11814 -1;14735 -1;15467 -1;14863 -1;15505 -1;15205 -1;15648 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03133 B09792.122;09116 B09792.153;12839 B09792.143;12975 B09792.149;14499 B09792.227;11141 B09792.131;14693 B09792.132;14765 B09792.133;15142 B09792.134;11220 B09792.152;14735 B09792.145;14863 B09792.150;15205 B09792.226;11814 B09792.135;15467 B09792.136;15505 B09792.137;15648 B09792.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2999661) 67108864, degreeTerms% "08371 1;08377 -1;17703 -1;19149 -1;19161 -1;20862 -1;19239 -1;26222 -1;26245 -1;30371 -1;19270 -1;26321 -1;26334 -1;30591 -1;20903 -1;30675 -1;30684 -1;36927 -1;32526 -1;32711 -1;32748 -1;33834 -1;35029 -1;37147 -1;37159 -1;37526 -1;35069 -1;37335 -1;37347 -1;37584 -1;35804 -1;37673 -1;37682 -1;37800 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08377 B09792.154;17703 B09792.155;19149 B09792.156;19161 B09792.157;20862 B09792.158;19239 B09792.159;26222 B09792.160;26245 B09792.161;30371 B09792.162;19270 B09792.163;26321 B09792.164;26334 B09792.165;30591 B09792.166;20903 B09792.167;30675 B09792.168;30684 B09792.169;36927 B09792.170;32526 B09792.171;32711 B09792.172;32748 B09792.173;33834 B09792.174;35029 B09792.175;37147 B09792.176;37159 B09792.177;37526 B09792.178;35069 B09792.179;37335 B09792.180;37347 B09792.181;37584 B09792.182;35804 B09792.183;37673 B09792.184;37682 B09792.185;37800 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-141383) 67108864, degreeTerms% "08371 1;08376 -1;18469 -1;19149 -1;20364 -1;20862 -1;25788 -1;26222 -1;28922 -1;30371 -1;25869 -1;26321 -1;30460 -1;30591 -1;30536 -1;30675 -1;36872 -1;36927 -1;28657 -1;32711 -1;29907 -1;33834 -1;37094 -1;37147 -1;37498 -1;37526 -1;37257 -1;37335 -1;37553 -1;37584 -1;37622 -1;37673 -1;37735 -1;37800 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08376 B09792.154;18469 B09792.187;19149 B09792.156;20364 B09792.188;20862 B09792.158;25788 B09792.189;26222 B09792.160;28922 B09792.190;30371 B09792.162;25869 B09792.191;26321 B09792.164;30460 B09792.192;30591 B09792.166;30536 B09792.193;30675 B09792.168;36872 B09792.194;36927 B09792.170;28657 B09792.195;32711 B09792.172;29907 B09792.196;33834 B09792.174;37094 B09792.197;37147 B09792.176;37498 B09792.198;37526 B09792.178;37257 B09792.199;37335 B09792.180;37553 B09792.200;37584 B09792.182;37622 B09792.201;37673 B09792.184;37735 B09792.202;37800 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2123463) 67108864, degreeTerms% "08371 1;08375 -1;18501 -1;19161 -1;20364 -1;20862 -1;25809 -1;26245 -1;28922 -1;30371 -1;25881 -1;26334 -1;30460 -1;30591 -1;30547 -1;30684 -1;36872 -1;36927 -1;28690 -1;32748 -1;29907 -1;33834 -1;37106 -1;37159 -1;37498 -1;37526 -1;37269 -1;37347 -1;37553 -1;37584 -1;37631 -1;37682 -1;37735 -1;37800 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08375 B09792.154;18501 B09792.203;19161 B09792.157;20364 B09792.188;20862 B09792.158;25809 B09792.204;26245 B09792.161;28922 B09792.190;30371 B09792.162;25881 B09792.205;26334 B09792.165;30460 B09792.192;30591 B09792.166;30547 B09792.206;30684 B09792.169;36872 B09792.194;36927 B09792.170;28690 B09792.207;32748 B09792.173;29907 B09792.196;33834 B09792.174;37106 B09792.208;37159 B09792.177;37498 B09792.198;37526 B09792.178;37269 B09792.209;37347 B09792.181;37553 B09792.200;37584 B09792.182;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-68403) 524288, degreeTerms% "08371 1;08374 -1;18852 -1;19239 -1;25788 -1;26222 -1;25809 -1;26245 -1;28922 -1;30371 -1;20836 -1;20903 -1;30536 -1;30675 -1;30547 -1;30684 -1;36872 -1;36927 -1;34920 -1;35029 -1;37094 -1;37147 -1;37106 -1;37159 -1;37498 -1;37526 -1;35705 -1;35804 -1;37622 -1;37673 -1;37631 -1;37682 -1;37735 -1;37800 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08374 B09792.154;18852 B09792.211;19239 B09792.159;25788 B09792.189;26222 B09792.160;25809 B09792.204;26245 B09792.161;28922 B09792.190;30371 B09792.162;20836 B09792.212;20903 B09792.167;30536 B09792.193;30675 B09792.168;30547 B09792.206;30684 B09792.169;36872 B09792.194;36927 B09792.170;34920 B09792.213;35029 B09792.175;37094 B09792.197;37147 B09792.176;37106 B09792.208;37159 B09792.177;37498 B09792.198;37526 B09792.178;35705 B09792.214;35804 B09792.183;37622 B09792.201;37673 B09792.184;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (107433) 67108864, degreeTerms% "08371 1;08373 -1;18868 -1;19270 -1;25869 -1;26321 -1;25881 -1;26334 -1;30460 -1;30591 -1;20836 -1;20903 -1;30536 -1;30675 -1;30547 -1;30684 -1;36872 -1;36927 -1;34943 -1;35069 -1;37257 -1;37335 -1;37269 -1;37347 -1;37553 -1;37584 -1;35705 -1;35804 -1;37622 -1;37673 -1;37631 -1;37682 -1;37735 -1;37800 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08373 B09792.154;18868 B09792.215;19270 B09792.163;25869 B09792.191;26321 B09792.164;25881 B09792.205;26334 B09792.165;30460 B09792.192;30591 B09792.166;20836 B09792.212;20903 B09792.167;30536 B09792.193;30675 B09792.168;30547 B09792.206;30684 B09792.169;36872 B09792.194;36927 B09792.170;34943 B09792.216;35069 B09792.179;37257 B09792.199;37335 B09792.180;37269 B09792.209;37347 B09792.181;37553 B09792.200;37584 B09792.182;35705 B09792.214;35804 B09792.183;37622 B09792.201;37673 B09792.184;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09904
end
