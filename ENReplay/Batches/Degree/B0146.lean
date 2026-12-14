module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09216
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1005109) 67108864, degreeTerms% "07885 1;07886 -1;24805 -1;25020 -1;25396 -1;25532 -1;27881 -1;28036 -1;29273 -1;29574 -1;29758 -1;29861 -1;30028 -1;30150 -1;33588 -1;33745 -1;34108 -1;34291 -1;35006 -1;35091 -1;35295 -1;35398 -1;35777 -1;35829 -1;36036 -1;36098 -1;36168 -1;36220 -1;36285 -1;36347 -1;36457 -1;36529 -1;36590 -1;36640 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07886 B09216.80;24805 B09216.148;25020 B09216.97;25396 B09216.121;25532 B09216.98;27881 B09216.133;28036 B09216.99;29273 B09216.122;29574 B09216.100;29758 B09216.139;29861 B09216.101;30028 B09216.123;30150 B09216.102;33588 B09216.134;33745 B09216.103;34108 B09216.124;34291 B09216.104;35006 B09216.143;35091 B09216.105;35295 B09216.125;35398 B09216.106;35777 B09216.135;35829 B09216.107;36036 B09216.126;36098 B09216.108;36168 B09216.140;36220 B09216.109;36285 B09216.127;36347 B09216.110;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-24209) 4194304, degreeTerms% "07892 1;07897 -1;17202 -1;17596 -1;19983 -1;20603 -1;20319 -1;20724 -1;23875 -1;24057 -1;25021 -2;25533 -2;28037 -2;29575 -2;29862 -2;30152 -2;33746 -2;34293 -2;35092 -1;35400 -1;35830 -1;36100 -1;36221 -1;36349 -1;36533 -1;36645 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07897 B09216.80;17202 B09216.81;17596 B09216.82;19983 B09216.83;20603 B09216.84;20319 B09216.85;20724 B09216.86;23875 B09216.87;24057 B09216.88;25021 B09216.89;25533 B09216.90;28037 B09216.91;29575 B09216.92;29862 B09216.144;30152 B09216.94;33746 B09216.95;34293 B09216.96;25021 B09216.97;25533 B09216.98;28037 B09216.99;29575 B09216.100;29862 B09216.145;30152 B09216.102;33746 B09216.103;34293 B09216.104;35092 B09216.105;35400 B09216.106;35830 B09216.107;36100 B09216.108;36221 B09216.109;36349 B09216.110;36533 B09216.111;36645 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-135881) 33554432, degreeTerms% "07892 1;07896 -1;17353 -1;17596 -1;20437 -1;20603 -1;20503 -1;20724 -1;23984 -1;24057 -1;25394 -2;25533 -2;29274 -2;29575 -2;30027 -2;30152 -2;34110 -2;34293 -2;35297 -1;35400 -1;36038 -1;36100 -1;36287 -1;36349 -1;36595 -1;36645 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07896 B09216.80;17353 B09216.113;17596 B09216.82;20437 B09216.149;20603 B09216.84;20503 B09216.115;20724 B09216.86;23984 B09216.150;24057 B09216.88;25394 B09216.151;25533 B09216.90;29274 B09216.118;29575 B09216.92;30027 B09216.152;30152 B09216.94;34110 B09216.120;34293 B09216.96;25394 B09216.153;25533 B09216.98;29274 B09216.122;29575 B09216.100;30027 B09216.154;30152 B09216.102;34110 B09216.124;34293 B09216.104;35297 B09216.125;35400 B09216.106;36038 B09216.126;36100 B09216.108;36287 B09216.127;36349 B09216.110;36595 B09216.128;36645 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1114699) 67108864, degreeTerms% "07892 1;07895 -1;19477 -1;19983 -1;20437 -1;20603 -1;23732 -1;23875 -1;23984 -1;24057 -1;27883 -2;28037 -2;29274 -2;29575 -2;33589 -2;33746 -2;34110 -2;34293 -2;35778 -1;35830 -1;36038 -1;36100 -1;36461 -1;36533 -1;36595 -1;36645 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07895 B09216.80;19477 B09216.129;19983 B09216.83;20437 B09216.149;20603 B09216.84;23732 B09216.130;23875 B09216.87;23984 B09216.150;24057 B09216.88;27883 B09216.131;28037 B09216.91;29274 B09216.118;29575 B09216.92;33589 B09216.132;33746 B09216.95;34110 B09216.120;34293 B09216.96;27883 B09216.133;28037 B09216.99;29274 B09216.122;29575 B09216.100;33589 B09216.134;33746 B09216.103;34110 B09216.124;34293 B09216.104;35778 B09216.135;35830 B09216.107;36038 B09216.126;36100 B09216.108;36461 B09216.136;36533 B09216.111;36595 B09216.128;36645 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-96485) 16777216, degreeTerms% "07892 1;07894 -1;20068 -1;20319 -1;20503 -1;20724 -1;23732 -1;23875 -1;23984 -1;24057 -1;29760 -2;29862 -2;30027 -2;30152 -2;33589 -2;33746 -2;34110 -2;34293 -2;36169 -1;36221 -1;36287 -1;36349 -1;36461 -1;36533 -1;36595 -1;36645 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07894 B09216.80;20068 B09216.137;20319 B09216.85;20503 B09216.115;20724 B09216.86;23732 B09216.130;23875 B09216.87;23984 B09216.150;24057 B09216.88;29760 B09216.138;29862 B09216.144;30027 B09216.152;30152 B09216.94;33589 B09216.132;33746 B09216.95;34110 B09216.120;34293 B09216.96;29760 B09216.139;29862 B09216.145;30027 B09216.154;30152 B09216.102;33589 B09216.134;33746 B09216.103;34110 B09216.124;34293 B09216.104;36169 B09216.140;36221 B09216.109;36287 B09216.127;36349 B09216.110;36461 B09216.136;36533 B09216.111;36595 B09216.128;36645 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-109535) 8388608, degreeTerms% "07892 1;07893 -1;24807 -1;25021 -1;25394 -1;25533 -1;27883 -1;28037 -1;29274 -1;29575 -1;29760 -1;29862 -1;30027 -1;30152 -1;33589 -1;33746 -1;34110 -1;34293 -1;35007 -1;35092 -1;35297 -1;35400 -1;35778 -1;35830 -1;36038 -1;36100 -1;36169 -1;36221 -1;36287 -1;36349 -1;36461 -1;36533 -1;36595 -1;36645 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07893 B09216.141;24807 B09216.142;25021 B09216.89;25394 B09216.151;25533 B09216.90;27883 B09216.131;28037 B09216.91;29274 B09216.118;29575 B09216.92;29760 B09216.138;29862 B09216.144;30027 B09216.152;30152 B09216.94;33589 B09216.132;33746 B09216.95;34110 B09216.120;34293 B09216.96;35007 B09216.143;35092 B09216.105;35297 B09216.125;35400 B09216.106;35778 B09216.135;35830 B09216.107;36038 B09216.126;36100 B09216.108;36169 B09216.140;36221 B09216.109;36287 B09216.127;36349 B09216.110;36461 B09216.136;36533 B09216.111;36595 B09216.128;36645 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-109535) 8388608, degreeTerms% "07892 1;07893 -1;24807 -1;25021 -1;25394 -1;25533 -1;27883 -1;28037 -1;29274 -1;29575 -1;29760 -1;29862 -1;30027 -1;30152 -1;33589 -1;33746 -1;34110 -1;34293 -1;35007 -1;35092 -1;35297 -1;35400 -1;35778 -1;35830 -1;36038 -1;36100 -1;36169 -1;36221 -1;36287 -1;36349 -1;36461 -1;36533 -1;36595 -1;36645 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-316203) 33554432, degreeTerms% "07898 1;07904 -1;17203 -1;17597 -1;19984 -1;20605 -1;20320 -1;20725 -1;23876 -1;24058 -1;25021 -1;25534 -1;28038 -1;29577 -1;29862 -1;30153 -1;33747 -1;34294 -1;25022 -1;25535 -1;28039 -1;29578 -1;29863 -1;30154 -1;33748 -1;34295 -1;35093 -1;35401 -1;35831 -1;36101 -1;36222 -1;36350 -1;36534 -1;36646 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07904 B09216.80;17203 B09216.81;17597 B09216.82;19984 B09216.83;20605 B09216.84;20320 B09216.85;20725 B09216.86;23876 B09216.87;24058 B09216.88;25021 B09216.146;25534 B09216.90;28038 B09216.91;29577 B09216.92;29862 B09216.93;30153 B09216.94;33747 B09216.95;34294 B09216.96;25022 B09216.97;25535 B09216.98;28039 B09216.99;29578 B09216.100;29863 B09216.101;30154 B09216.102;33748 B09216.103;34295 B09216.104;35093 B09216.105;35401 B09216.106;35831 B09216.107;36101 B09216.108;36222 B09216.109;36350 B09216.110;36534 B09216.111;36646 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-925433) 67108864, degreeTerms% "07898 1;07903 -1;17354 -1;17597 -1;20439 -1;20605 -1;20505 -1;20725 -1;23986 -1;24058 -1;25393 -1;25534 -1;29276 -1;29577 -1;30026 -1;30153 -1;34111 -1;34294 -1;25396 -1;25535 -1;29277 -1;29578 -1;30028 -1;30154 -1;34112 -1;34295 -1;35298 -1;35401 -1;36039 -1;36101 -1;36288 -1;36350 -1;36596 -1;36646 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07903 B09216.80;17354 B09216.113;17597 B09216.82;20439 B09216.149;20605 B09216.84;20505 B09216.115;20725 B09216.86;23986 B09216.150;24058 B09216.88;25393 B09216.151;25534 B09216.90;29276 B09216.118;29577 B09216.92;30026 B09216.152;30153 B09216.94;34111 B09216.120;34294 B09216.96;25396 B09216.153;25535 B09216.98;29277 B09216.122;29578 B09216.100;30028 B09216.154;30154 B09216.102;34112 B09216.124;34295 B09216.104;35298 B09216.125;35401 B09216.106;36039 B09216.126;36101 B09216.108;36288 B09216.127;36350 B09216.110;36596 B09216.128;36646 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-512093) 67108864, degreeTerms% "07898 1;07902 -1;19495 -1;19984 -1;20439 -1;20605 -1;23733 -1;23876 -1;23986 -1;24058 -1;27886 -1;28038 -1;29276 -1;29577 -1;33590 -1;33747 -1;34111 -1;34294 -1;27887 -1;28039 -1;29277 -1;29578 -1;33591 -1;33748 -1;34112 -1;34295 -1;35779 -1;35831 -1;36039 -1;36101 -1;36462 -1;36534 -1;36596 -1;36646 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07902 B09216.80;19495 B09216.129;19984 B09216.83;20439 B09216.149;20605 B09216.84;23733 B09216.130;23876 B09216.87;23986 B09216.150;24058 B09216.88;27886 B09216.131;28038 B09216.91;29276 B09216.118;29577 B09216.92;33590 B09216.132;33747 B09216.95;34111 B09216.120;34294 B09216.96;27887 B09216.133;28039 B09216.99;29277 B09216.122;29578 B09216.100;33591 B09216.134;33748 B09216.103;34112 B09216.124;34295 B09216.104;35779 B09216.135;35831 B09216.107;36039 B09216.126;36101 B09216.108;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-287175) 33554432, degreeTerms% "07898 1;07901 -1;20069 -1;20320 -1;20505 -1;20725 -1;23733 -1;23876 -1;23986 -1;24058 -1;29759 -1;29862 -1;30026 -1;30153 -1;33590 -1;33747 -1;34111 -1;34294 -1;29761 -1;29863 -1;30028 -1;30154 -1;33591 -1;33748 -1;34112 -1;34295 -1;36170 -1;36222 -1;36288 -1;36350 -1;36462 -1;36534 -1;36596 -1;36646 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07901 B09216.80;20069 B09216.137;20320 B09216.85;20505 B09216.115;20725 B09216.86;23733 B09216.130;23876 B09216.87;23986 B09216.150;24058 B09216.88;29759 B09216.138;29862 B09216.93;30026 B09216.152;30153 B09216.94;33590 B09216.132;33747 B09216.95;34111 B09216.120;34294 B09216.96;29761 B09216.139;29863 B09216.101;30028 B09216.154;30154 B09216.102;33591 B09216.134;33748 B09216.103;34112 B09216.124;34295 B09216.104;36170 B09216.140;36222 B09216.109;36288 B09216.127;36350 B09216.110;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-129197) 16777216, degreeTerms% "07898 1;07900 -1;24806 -1;25021 -1;25393 -1;25534 -1;27886 -1;28038 -1;29276 -1;29577 -1;29759 -1;29862 -1;30026 -1;30153 -1;33590 -1;33747 -1;34111 -1;34294 -1;35008 -1;35093 -1;35298 -1;35401 -1;35779 -1;35831 -1;36039 -1;36101 -1;36170 -1;36222 -1;36288 -1;36350 -1;36462 -1;36534 -1;36596 -1;36646 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07900 B09216.80;24806 B09216.142;25021 B09216.146;25393 B09216.151;25534 B09216.90;27886 B09216.131;28038 B09216.91;29276 B09216.118;29577 B09216.92;29759 B09216.138;29862 B09216.93;30026 B09216.152;30153 B09216.94;33590 B09216.132;33747 B09216.95;34111 B09216.120;34294 B09216.96;35008 B09216.143;35093 B09216.105;35298 B09216.125;35401 B09216.106;35779 B09216.135;35831 B09216.107;36039 B09216.126;36101 B09216.108;36170 B09216.140;36222 B09216.109;36288 B09216.127;36350 B09216.110;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-434939) 67108864, degreeTerms% "07898 1;07899 -1;24808 -1;25022 -1;25396 -1;25535 -1;27887 -1;28039 -1;29277 -1;29578 -1;29761 -1;29863 -1;30028 -1;30154 -1;33591 -1;33748 -1;34112 -1;34295 -1;35008 -1;35093 -1;35298 -1;35401 -1;35779 -1;35831 -1;36039 -1;36101 -1;36170 -1;36222 -1;36288 -1;36350 -1;36462 -1;36534 -1;36596 -1;36646 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07899 B09216.80;24808 B09216.148;25022 B09216.97;25396 B09216.153;25535 B09216.98;27887 B09216.133;28039 B09216.99;29277 B09216.122;29578 B09216.100;29761 B09216.139;29863 B09216.101;30028 B09216.154;30154 B09216.102;33591 B09216.134;33748 B09216.103;34112 B09216.124;34295 B09216.104;35008 B09216.143;35093 B09216.105;35298 B09216.125;35401 B09216.106;35779 B09216.135;35831 B09216.107;36039 B09216.126;36101 B09216.108;36170 B09216.140;36222 B09216.109;36288 B09216.127;36350 B09216.110;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-445629) 33554432, degreeTerms% "07905 1;07910 -1;17204 -1;17598 -1;19985 -1;20607 -1;20321 -1;20726 -1;23877 -1;24060 -1;25023 -2;25536 -2;28041 -2;29580 -2;29865 -2;30157 -2;33752 -2;34299 -2;35095 -1;35403 -1;35834 -1;36104 -1;36225 -1;36353 -1;36535 -1;36647 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07910 B09216.80;17204 B09216.81;17598 B09216.82;19985 B09216.83;20607 B09216.84;20321 B09216.85;20726 B09216.86;23877 B09216.87;24060 B09216.88;25023 B09216.89;25536 B09216.90;28041 B09216.91;29580 B09216.92;29865 B09216.93;30157 B09216.94;33752 B09216.95;34299 B09216.96;25023 B09216.97;25536 B09216.98;28041 B09216.99;29580 B09216.100;29865 B09216.101;30157 B09216.102;33752 B09216.103;34299 B09216.104;35095 B09216.105;35403 B09216.106;35834 B09216.107;36104 B09216.108;36225 B09216.109;36353 B09216.110;36535 B09216.111;36647 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1072511) 67108864, degreeTerms% "07905 1;07909 -1;17359 -1;17598 -1;20440 -1;20607 -1;20509 -1;20726 -1;23987 -1;24060 -1;25397 -2;25536 -2;29279 -2;29580 -2;30030 -2;30157 -2;34116 -2;34299 -2;35300 -1;35403 -1;36042 -1;36104 -1;36291 -1;36353 -1;36597 -1;36647 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07909 B09216.80;17359 B09216.113;17598 B09216.82;20440 B09216.149;20607 B09216.84;20509 B09216.115;20726 B09216.86;23987 B09216.150;24060 B09216.88;25397 B09216.117;25536 B09216.90;29279 B09216.118;29580 B09216.92;30030 B09216.152;30157 B09216.94;34116 B09216.120;34299 B09216.96;25397 B09216.121;25536 B09216.98;29279 B09216.122;29580 B09216.100;30030 B09216.154;30157 B09216.102;34116 B09216.124;34299 B09216.104;35300 B09216.125;35403 B09216.106;36042 B09216.126;36104 B09216.108;36291 B09216.127;36353 B09216.110;36597 B09216.128;36647 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-106151) 16777216, degreeTerms% "07905 1;07908 -1;19483 -1;19985 -1;20440 -1;20607 -1;23734 -1;23877 -1;23987 -1;24060 -1;27885 -2;28041 -2;29279 -2;29580 -2;33595 -2;33752 -2;34116 -2;34299 -2;35782 -1;35834 -1;36042 -1;36104 -1;36463 -1;36535 -1;36597 -1;36647 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07908 B09216.80;19483 B09216.129;19985 B09216.83;20440 B09216.149;20607 B09216.84;23734 B09216.130;23877 B09216.87;23987 B09216.150;24060 B09216.88;27885 B09216.131;28041 B09216.91;29279 B09216.118;29580 B09216.92;33595 B09216.132;33752 B09216.95;34116 B09216.120;34299 B09216.96;27885 B09216.133;28041 B09216.99;29279 B09216.122;29580 B09216.100;33595 B09216.134;33752 B09216.103;34116 B09216.124;34299 B09216.104;35782 B09216.135;35834 B09216.107;36042 B09216.126;36104 B09216.108;36463 B09216.136;36535 B09216.111;36597 B09216.128;36647 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-229297) 8388608, degreeTerms% "07905 1;07907 -1;20070 -1;20321 -1;20509 -1;20726 -1;23734 -1;23877 -1;23987 -1;24060 -1;29763 -2;29865 -2;30030 -2;30157 -2;33595 -2;33752 -2;34116 -2;34299 -2;36173 -1;36225 -1;36291 -1;36353 -1;36463 -1;36535 -1;36597 -1;36647 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07907 B09216.80;20070 B09216.137;20321 B09216.85;20509 B09216.115;20726 B09216.86;23734 B09216.130;23877 B09216.87;23987 B09216.150;24060 B09216.88;29763 B09216.138;29865 B09216.93;30030 B09216.152;30157 B09216.94;33595 B09216.132;33752 B09216.95;34116 B09216.120;34299 B09216.96;29763 B09216.139;29865 B09216.101;30030 B09216.154;30157 B09216.102;33595 B09216.134;33752 B09216.103;34116 B09216.124;34299 B09216.104;36173 B09216.140;36225 B09216.109;36291 B09216.127;36353 B09216.110;36463 B09216.136;36535 B09216.111;36597 B09216.128;36647 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-362099) 67108864, degreeTerms% "07905 1;07906 -1;24810 -1;25023 -1;25397 -1;25536 -1;27885 -1;28041 -1;29279 -1;29580 -1;29763 -1;29865 -1;30030 -1;30157 -1;33595 -1;33752 -1;34116 -1;34299 -1;35010 -1;35095 -1;35300 -1;35403 -1;35782 -1;35834 -1;36042 -1;36104 -1;36173 -1;36225 -1;36291 -1;36353 -1;36463 -1;36535 -1;36597 -1;36647 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07906 B09216.141;24810 B09216.142;25023 B09216.89;25397 B09216.117;25536 B09216.90;27885 B09216.131;28041 B09216.91;29279 B09216.118;29580 B09216.92;29763 B09216.138;29865 B09216.93;30030 B09216.152;30157 B09216.94;33595 B09216.132;33752 B09216.95;34116 B09216.120;34299 B09216.96;35010 B09216.143;35095 B09216.105;35300 B09216.125;35403 B09216.106;35782 B09216.135;35834 B09216.107;36042 B09216.126;36104 B09216.108;36173 B09216.140;36225 B09216.109;36291 B09216.127;36353 B09216.110;36463 B09216.136;36535 B09216.111;36597 B09216.128;36647 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-362099) 67108864, degreeTerms% "07905 1;07906 -1;24810 -1;25023 -1;25397 -1;25536 -1;27885 -1;28041 -1;29279 -1;29580 -1;29763 -1;29865 -1;30030 -1;30157 -1;33595 -1;33752 -1;34116 -1;34299 -1;35010 -1;35095 -1;35300 -1;35403 -1;35782 -1;35834 -1;36042 -1;36104 -1;36173 -1;36225 -1;36291 -1;36353 -1;36463 -1;36535 -1;36597 -1;36647 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1015179) 67108864, degreeTerms% "07911 1;07916 -1;17205 -1;17599 -1;19979 -1;20608 -1;20331 -1;20733 -1;23879 -1;24061 -1;25024 -2;25538 -2;28031 -2;29582 -2;29877 -2;30181 -2;33765 -2;34313 -2;35104 -1;35413 -1;35835 -1;36105 -1;36226 -1;36354 -1;36536 -1;36648 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07916 B09216.80;17205 B09216.81;17599 B09216.82;19979 B09216.155;20608 B09216.84;20331 B09216.85;20733 B09216.86;23879 B09216.87;24061 B09216.88;25024 B09216.89;25538 B09216.90;28031 B09216.156;29582 B09216.92;29877 B09216.144;30181 B09216.94;33765 B09216.95;34313 B09216.96;25024 B09216.97;25538 B09216.98;28031 B09216.157;29582 B09216.100;29877 B09216.145;30181 B09216.102;33765 B09216.103;34313 B09216.104;35104 B09216.105;35413 B09216.106;35835 B09216.107;36105 B09216.108;36226 B09216.158;36354 B09216.159;36536 B09216.111;36648 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1178745) 67108864, degreeTerms% "07911 1;07915 -1;17380 -1;17599 -1;20441 -1;20608 -1;20539 -1;20733 -1;23989 -1;24061 -1;25398 -2;25538 -2;29281 -2;29582 -2;30042 -2;30181 -2;34117 -2;34313 -2;35301 -1;35413 -1;36043 -1;36105 -1;36301 -1;36354 -1;36598 -1;36648 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07915 B09216.80;17380 B09216.113;17599 B09216.82;20441 B09216.114;20608 B09216.84;20539 B09216.115;20733 B09216.86;23989 B09216.116;24061 B09216.88;25398 B09216.117;25538 B09216.90;29281 B09216.118;29582 B09216.92;30042 B09216.119;30181 B09216.94;34117 B09216.120;34313 B09216.96;25398 B09216.121;25538 B09216.98;29281 B09216.122;29582 B09216.100;30042 B09216.123;30181 B09216.102;34117 B09216.124;34313 B09216.104;35301 B09216.125;35413 B09216.106;36043 B09216.126;36105 B09216.108;36301 B09216.127;36354 B09216.159;36598 B09216.128;36648 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1567625) 67108864, degreeTerms% "07911 1;07914 -1;19466 -1;19979 -1;20441 -1;20608 -1;23737 -1;23879 -1;23989 -1;24061 -1;27868 -2;28031 -2;29281 -2;29582 -2;33596 -2;33765 -2;34117 -2;34313 -2;35783 -1;35835 -1;36043 -1;36105 -1;36464 -1;36536 -1;36598 -1;36648 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07914 B09216.80;19466 B09216.129;19979 B09216.155;20441 B09216.114;20608 B09216.84;23737 B09216.130;23879 B09216.87;23989 B09216.116;24061 B09216.88;27868 B09216.131;28031 B09216.156;29281 B09216.118;29582 B09216.92;33596 B09216.132;33765 B09216.95;34117 B09216.120;34313 B09216.96;27868 B09216.133;28031 B09216.157;29281 B09216.122;29582 B09216.100;33596 B09216.134;33765 B09216.103;34117 B09216.124;34313 B09216.104;35783 B09216.135;35835 B09216.107;36043 B09216.126;36105 B09216.108;36464 B09216.136;36536 B09216.111;36598 B09216.128;36648 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-863243) 67108864, degreeTerms% "07911 1;07913 -1;20079 -1;20331 -1;20539 -1;20733 -1;23737 -1;23879 -1;23989 -1;24061 -1;29784 -2;29877 -2;30042 -2;30181 -2;33596 -2;33765 -2;34117 -2;34313 -2;36182 -1;36226 -1;36301 -1;36354 -1;36464 -1;36536 -1;36598 -1;36648 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07913 B09216.80;20079 B09216.137;20331 B09216.85;20539 B09216.115;20733 B09216.86;23737 B09216.130;23879 B09216.87;23989 B09216.116;24061 B09216.88;29784 B09216.138;29877 B09216.144;30042 B09216.119;30181 B09216.94;33596 B09216.132;33765 B09216.95;34117 B09216.120;34313 B09216.96;29784 B09216.139;29877 B09216.145;30042 B09216.123;30181 B09216.102;33596 B09216.134;33765 B09216.103;34117 B09216.124;34313 B09216.104;36182 B09216.140;36226 B09216.158;36301 B09216.127;36354 B09216.159;36464 B09216.136;36536 B09216.111;36598 B09216.128;36648 B09216.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-467451) 33554432, degreeTerms% "07911 1;07912 -1;24820 -1;25024 -1;25398 -1;25538 -1;27868 -1;28031 -1;29281 -1;29582 -1;29784 -1;29877 -1;30042 -1;30181 -1;33596 -1;33765 -1;34117 -1;34313 -1;35011 -1;35104 -1;35301 -1;35413 -1;35783 -1;35835 -1;36043 -1;36105 -1;36182 -1;36226 -1;36301 -1;36354 -1;36464 -1;36536 -1;36598 -1;36648 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07912 B09216.141;24820 B09216.142;25024 B09216.89;25398 B09216.117;25538 B09216.90;27868 B09216.131;28031 B09216.156;29281 B09216.118;29582 B09216.92;29784 B09216.138;29877 B09216.144;30042 B09216.119;30181 B09216.94;33596 B09216.132;33765 B09216.95;34117 B09216.120;34313 B09216.96;35011 B09216.143;35104 B09216.105;35301 B09216.125;35413 B09216.106;35783 B09216.135;35835 B09216.107;36043 B09216.126;36105 B09216.108;36182 B09216.140;36226 B09216.158;36301 B09216.127;36354 B09216.159;36464 B09216.136;36536 B09216.111;36598 B09216.128;36648 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-467451) 33554432, degreeTerms% "07911 1;07912 -1;24820 -1;25024 -1;25398 -1;25538 -1;27868 -1;28031 -1;29281 -1;29582 -1;29784 -1;29877 -1;30042 -1;30181 -1;33596 -1;33765 -1;34117 -1;34313 -1;35011 -1;35104 -1;35301 -1;35413 -1;35783 -1;35835 -1;36043 -1;36105 -1;36182 -1;36226 -1;36301 -1;36354 -1;36464 -1;36536 -1;36598 -1;36648 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-292825) 33554432, degreeTerms% "07917 1;07922 -1;17206 -1;17600 -1;19982 -1;20610 -1;20324 -1;20728 -1;23880 -1;24063 -1;25027 -2;25540 -2;28036 -2;29585 -2;29869 -2;30171 -2;33766 -2;34314 -2;35105 -1;35414 -1;35836 -1;36106 -1;36227 -1;36355 -1;36537 -1;36649 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07922 B09216.80;17206 B09216.81;17600 B09216.82;19982 B09216.155;20610 B09216.84;20324 B09216.85;20728 B09216.86;23880 B09216.87;24063 B09216.88;25027 B09216.89;25540 B09216.90;28036 B09216.156;29585 B09216.92;29869 B09216.93;30171 B09216.94;33766 B09216.95;34314 B09216.96;25027 B09216.97;25540 B09216.98;28036 B09216.157;29585 B09216.100;29869 B09216.101;30171 B09216.102;33766 B09216.103;34314 B09216.104;35105 B09216.105;35414 B09216.106;35836 B09216.107;36106 B09216.108;36227 B09216.109;36355 B09216.110;36537 B09216.111;36649 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1956469) 67108864, degreeTerms% "07917 1;07921 -1;17381 -1;17600 -1;20442 -1;20610 -1;20535 -1;20728 -1;23990 -1;24063 -1;25400 -2;25540 -2;29283 -2;29585 -2;30032 -2;30171 -2;34118 -2;34314 -2;35302 -1;35414 -1;36044 -1;36106 -1;36293 -1;36355 -1;36599 -1;36649 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07921 B09216.80;17381 B09216.113;17600 B09216.82;20442 B09216.114;20610 B09216.84;20535 B09216.115;20728 B09216.86;23990 B09216.116;24063 B09216.88;25400 B09216.117;25540 B09216.90;29283 B09216.118;29585 B09216.92;30032 B09216.119;30171 B09216.94;34118 B09216.120;34314 B09216.96;25400 B09216.121;25540 B09216.98;29283 B09216.122;29585 B09216.100;30032 B09216.123;30171 B09216.102;34118 B09216.124;34314 B09216.104;35302 B09216.125;35414 B09216.106;36044 B09216.126;36106 B09216.108;36293 B09216.127;36355 B09216.110;36599 B09216.128;36649 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-927169) 67108864, degreeTerms% "07917 1;07920 -1;19472 -1;19982 -1;20442 -1;20610 -1;23738 -1;23880 -1;23990 -1;24063 -1;27872 -2;28036 -2;29283 -2;29585 -2;33597 -2;33766 -2;34118 -2;34314 -2;35784 -1;35836 -1;36044 -1;36106 -1;36465 -1;36537 -1;36599 -1;36649 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07920 B09216.80;19472 B09216.129;19982 B09216.155;20442 B09216.114;20610 B09216.84;23738 B09216.130;23880 B09216.87;23990 B09216.116;24063 B09216.88;27872 B09216.131;28036 B09216.156;29283 B09216.118;29585 B09216.92;33597 B09216.132;33766 B09216.95;34118 B09216.120;34314 B09216.96;27872 B09216.133;28036 B09216.157;29283 B09216.122;29585 B09216.100;33597 B09216.134;33766 B09216.103;34118 B09216.124;34314 B09216.104;35784 B09216.135;35836 B09216.107;36044 B09216.126;36106 B09216.108;36465 B09216.136;36537 B09216.111;36599 B09216.128;36649 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-436353) 33554432, degreeTerms% "07917 1;07919 -1;20073 -1;20324 -1;20535 -1;20728 -1;23738 -1;23880 -1;23990 -1;24063 -1;29767 -2;29869 -2;30032 -2;30171 -2;33597 -2;33766 -2;34118 -2;34314 -2;36175 -1;36227 -1;36293 -1;36355 -1;36465 -1;36537 -1;36599 -1;36649 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07919 B09216.80;20073 B09216.137;20324 B09216.85;20535 B09216.115;20728 B09216.86;23738 B09216.130;23880 B09216.87;23990 B09216.116;24063 B09216.88;29767 B09216.138;29869 B09216.93;30032 B09216.119;30171 B09216.94;33597 B09216.132;33766 B09216.95;34118 B09216.120;34314 B09216.96;29767 B09216.139;29869 B09216.101;30032 B09216.123;30171 B09216.102;33597 B09216.134;33766 B09216.103;34118 B09216.124;34314 B09216.104;36175 B09216.140;36227 B09216.109;36293 B09216.127;36355 B09216.110;36465 B09216.136;36537 B09216.111;36599 B09216.128;36649 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-516799) 67108864, degreeTerms% "07917 1;07918 -1;24821 -1;25027 -1;25400 -1;25540 -1;27872 -1;28036 -1;29283 -1;29585 -1;29767 -1;29869 -1;30032 -1;30171 -1;33597 -1;33766 -1;34118 -1;34314 -1;35012 -1;35105 -1;35302 -1;35414 -1;35784 -1;35836 -1;36044 -1;36106 -1;36175 -1;36227 -1;36293 -1;36355 -1;36465 -1;36537 -1;36599 -1;36649 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07918 B09216.141;24821 B09216.142;25027 B09216.89;25400 B09216.117;25540 B09216.90;27872 B09216.131;28036 B09216.156;29283 B09216.118;29585 B09216.92;29767 B09216.138;29869 B09216.93;30032 B09216.119;30171 B09216.94;33597 B09216.132;33766 B09216.95;34118 B09216.120;34314 B09216.96;35012 B09216.143;35105 B09216.105;35302 B09216.125;35414 B09216.106;35784 B09216.135;35836 B09216.107;36044 B09216.126;36106 B09216.108;36175 B09216.140;36227 B09216.109;36293 B09216.127;36355 B09216.110;36465 B09216.136;36537 B09216.111;36599 B09216.128;36649 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-516799) 67108864, degreeTerms% "07917 1;07918 -1;24821 -1;25027 -1;25400 -1;25540 -1;27872 -1;28036 -1;29283 -1;29585 -1;29767 -1;29869 -1;30032 -1;30171 -1;33597 -1;33766 -1;34118 -1;34314 -1;35012 -1;35105 -1;35302 -1;35414 -1;35784 -1;35836 -1;36044 -1;36106 -1;36175 -1;36227 -1;36293 -1;36355 -1;36465 -1;36537 -1;36599 -1;36649 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-982413) 33554432, degreeTerms% "07923 1;07929 -1;17207 -1;17601 -1;19981 -1;20611 -1;20333 -1;20735 -1;23881 -1;24064 -1;25025 -1;25539 -1;28033 -1;29584 -1;29878 -1;30182 -1;33767 -1;34315 -1;25028 -1;25541 -1;28035 -1;29586 -1;29879 -1;30183 -1;33768 -1;34316 -1;35106 -1;35415 -1;35837 -1;36107 -1;36228 -1;36356 -1;36538 -1;36650 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07929 B09216.80;17207 B09216.81;17601 B09216.82;19981 B09216.155;20611 B09216.84;20333 B09216.85;20735 B09216.86;23881 B09216.87;24064 B09216.88;25025 B09216.89;25539 B09216.90;28033 B09216.156;29584 B09216.92;29878 B09216.93;30182 B09216.94;33767 B09216.95;34315 B09216.96;25028 B09216.97;25541 B09216.98;28035 B09216.157;29586 B09216.100;29879 B09216.145;30183 B09216.102;33768 B09216.103;34316 B09216.104;35106 B09216.105;35415 B09216.106;35837 B09216.107;36107 B09216.108;36228 B09216.158;36356 B09216.159;36538 B09216.111;36650 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2045463) 67108864, degreeTerms% "07923 1;07928 -1;17382 -1;17601 -1;20443 -1;20611 -1;20540 -1;20735 -1;23991 -1;24064 -1;25399 -1;25539 -1;29282 -1;29584 -1;30043 -1;30182 -1;34119 -1;34315 -1;25401 -1;25541 -1;29284 -1;29586 -1;30044 -1;30183 -1;34120 -1;34316 -1;35303 -1;35415 -1;36045 -1;36107 -1;36302 -1;36356 -1;36600 -1;36650 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07928 B09216.80;17382 B09216.113;17601 B09216.82;20443 B09216.114;20611 B09216.84;20540 B09216.115;20735 B09216.86;23991 B09216.116;24064 B09216.88;25399 B09216.117;25539 B09216.90;29282 B09216.118;29584 B09216.92;30043 B09216.119;30182 B09216.94;34119 B09216.120;34315 B09216.96;25401 B09216.121;25541 B09216.98;29284 B09216.122;29586 B09216.100;30044 B09216.123;30183 B09216.102;34120 B09216.124;34316 B09216.104;35303 B09216.125;35415 B09216.106;36045 B09216.126;36107 B09216.108;36302 B09216.127;36356 B09216.159;36600 B09216.128;36650 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1558581) 67108864, degreeTerms% "07923 1;07927 -1;19471 -1;19981 -1;20443 -1;20611 -1;23739 -1;23881 -1;23991 -1;24064 -1;27870 -1;28033 -1;29282 -1;29584 -1;33598 -1;33767 -1;34119 -1;34315 -1;27871 -1;28035 -1;29284 -1;29586 -1;33599 -1;33768 -1;34120 -1;34316 -1;35785 -1;35837 -1;36045 -1;36107 -1;36466 -1;36538 -1;36600 -1;36650 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07927 B09216.80;19471 B09216.129;19981 B09216.155;20443 B09216.114;20611 B09216.84;23739 B09216.130;23881 B09216.87;23991 B09216.116;24064 B09216.88;27870 B09216.131;28033 B09216.156;29282 B09216.118;29584 B09216.92;33598 B09216.132;33767 B09216.95;34119 B09216.120;34315 B09216.96;27871 B09216.133;28035 B09216.157;29284 B09216.122;29586 B09216.100;33599 B09216.134;33768 B09216.103;34120 B09216.124;34316 B09216.104;35785 B09216.135;35837 B09216.107;36045 B09216.126;36107 B09216.108;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1068933) 67108864, degreeTerms% "07923 1;07926 -1;20080 -1;20333 -1;20540 -1;20735 -1;23739 -1;23881 -1;23991 -1;24064 -1;29776 -1;29878 -1;30043 -1;30182 -1;33598 -1;33767 -1;34119 -1;34315 -1;29785 -1;29879 -1;30044 -1;30183 -1;33599 -1;33768 -1;34120 -1;34316 -1;36183 -1;36228 -1;36302 -1;36356 -1;36466 -1;36538 -1;36600 -1;36650 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07926 B09216.80;20080 B09216.137;20333 B09216.85;20540 B09216.115;20735 B09216.86;23739 B09216.130;23881 B09216.87;23991 B09216.116;24064 B09216.88;29776 B09216.138;29878 B09216.93;30043 B09216.119;30182 B09216.94;33598 B09216.132;33767 B09216.95;34119 B09216.120;34315 B09216.96;29785 B09216.139;29879 B09216.145;30044 B09216.123;30183 B09216.102;33599 B09216.134;33768 B09216.103;34120 B09216.124;34316 B09216.104;36183 B09216.140;36228 B09216.158;36302 B09216.127;36356 B09216.159;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-437741) 33554432, degreeTerms% "07923 1;07925 -1;24812 -1;25025 -1;25399 -1;25539 -1;27870 -1;28033 -1;29282 -1;29584 -1;29776 -1;29878 -1;30043 -1;30182 -1;33598 -1;33767 -1;34119 -1;34315 -1;35013 -1;35106 -1;35303 -1;35415 -1;35785 -1;35837 -1;36045 -1;36107 -1;36183 -1;36228 -1;36302 -1;36356 -1;36466 -1;36538 -1;36600 -1;36650 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07925 B09216.80;24812 B09216.142;25025 B09216.89;25399 B09216.117;25539 B09216.90;27870 B09216.131;28033 B09216.156;29282 B09216.118;29584 B09216.92;29776 B09216.138;29878 B09216.93;30043 B09216.119;30182 B09216.94;33598 B09216.132;33767 B09216.95;34119 B09216.120;34315 B09216.96;35013 B09216.143;35106 B09216.105;35303 B09216.125;35415 B09216.106;35785 B09216.135;35837 B09216.107;36045 B09216.126;36107 B09216.108;36183 B09216.140;36228 B09216.158;36302 B09216.127;36356 B09216.159;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1141217) 67108864, degreeTerms% "07923 1;07924 -1;24822 -1;25028 -1;25401 -1;25541 -1;27871 -1;28035 -1;29284 -1;29586 -1;29785 -1;29879 -1;30044 -1;30183 -1;33599 -1;33768 -1;34120 -1;34316 -1;35013 -1;35106 -1;35303 -1;35415 -1;35785 -1;35837 -1;36045 -1;36107 -1;36183 -1;36228 -1;36302 -1;36356 -1;36466 -1;36538 -1;36600 -1;36650 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07924 B09216.80;24822 B09216.148;25028 B09216.97;25401 B09216.121;25541 B09216.98;27871 B09216.133;28035 B09216.157;29284 B09216.122;29586 B09216.100;29785 B09216.139;29879 B09216.145;30044 B09216.123;30183 B09216.102;33599 B09216.134;33768 B09216.103;34120 B09216.124;34316 B09216.104;35013 B09216.143;35106 B09216.105;35303 B09216.125;35415 B09216.106;35785 B09216.135;35837 B09216.107;36045 B09216.126;36107 B09216.108;36183 B09216.140;36228 B09216.158;36302 B09216.127;36356 B09216.159;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1327279) 67108864, degreeTerms% "07930 1;07935 -1;17209 -1;17602 -1;19983 -1;20612 -1;20334 -1;20736 -1;23882 -1;24065 -1;25029 -2;25542 -2;28037 -2;29587 -2;29880 -2;30185 -2;33769 -2;34318 -2;35107 -1;35417 -1;35838 -1;36109 -1;36231 -1;36360 -1;36542 -1;36654 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07935 B09216.80;17209 B09216.81;17602 B09216.82;19983 B09216.155;20612 B09216.84;20334 B09216.85;20736 B09216.86;23882 B09216.87;24065 B09216.88;25029 B09216.89;25542 B09216.90;28037 B09216.156;29587 B09216.92;29880 B09216.144;30185 B09216.94;33769 B09216.95;34318 B09216.96;25029 B09216.97;25542 B09216.98;28037 B09216.157;29587 B09216.100;29880 B09216.145;30185 B09216.102;33769 B09216.103;34318 B09216.104;35107 B09216.105;35417 B09216.106;35838 B09216.107;36109 B09216.108;36231 B09216.158;36360 B09216.159;36542 B09216.111;36654 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-191211) 16777216, degreeTerms% "07930 1;07934 -1;17363 -1;17602 -1;20444 -1;20612 -1;20515 -1;20736 -1;23992 -1;24065 -1;25402 -2;25542 -2;29285 -2;29587 -2;30045 -2;30185 -2;34122 -2;34318 -2;35305 -1;35417 -1;36047 -1;36109 -1;36304 -1;36360 -1;36604 -1;36654 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07934 B09216.80;17363 B09216.113;17602 B09216.82;20444 B09216.114;20612 B09216.84;20515 B09216.115;20736 B09216.86;23992 B09216.116;24065 B09216.88;25402 B09216.117;25542 B09216.90;29285 B09216.118;29587 B09216.92;30045 B09216.119;30185 B09216.94;34122 B09216.120;34318 B09216.96;25402 B09216.121;25542 B09216.98;29285 B09216.122;29587 B09216.100;30045 B09216.123;30185 B09216.102;34122 B09216.124;34318 B09216.104;35305 B09216.125;35417 B09216.106;36047 B09216.126;36109 B09216.108;36304 B09216.127;36360 B09216.159;36604 B09216.128;36654 B09216.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1572823) 67108864, degreeTerms% "07930 1;07933 -1;19467 -1;19983 -1;20444 -1;20612 -1;23740 -1;23882 -1;23992 -1;24065 -1;27873 -2;28037 -2;29285 -2;29587 -2;33600 -2;33769 -2;34122 -2;34318 -2;35786 -1;35838 -1;36047 -1;36109 -1;36470 -1;36542 -1;36604 -1;36654 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07933 B09216.80;19467 B09216.129;19983 B09216.155;20444 B09216.114;20612 B09216.84;23740 B09216.130;23882 B09216.87;23992 B09216.116;24065 B09216.88;27873 B09216.131;28037 B09216.156;29285 B09216.118;29587 B09216.92;33600 B09216.132;33769 B09216.95;34122 B09216.120;34318 B09216.96;27873 B09216.133;28037 B09216.157;29285 B09216.122;29587 B09216.100;33600 B09216.134;33769 B09216.103;34122 B09216.124;34318 B09216.104;35786 B09216.135;35838 B09216.107;36047 B09216.126;36109 B09216.108;36470 B09216.136;36542 B09216.111;36604 B09216.128;36654 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-650937) 67108864, degreeTerms% "07930 1;07932 -1;20081 -1;20334 -1;20515 -1;20736 -1;23740 -1;23882 -1;23992 -1;24065 -1;29787 -2;29880 -2;30045 -2;30185 -2;33600 -2;33769 -2;34122 -2;34318 -2;36184 -1;36231 -1;36304 -1;36360 -1;36470 -1;36542 -1;36604 -1;36654 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07932 B09216.80;20081 B09216.137;20334 B09216.85;20515 B09216.115;20736 B09216.86;23740 B09216.130;23882 B09216.87;23992 B09216.116;24065 B09216.88;29787 B09216.138;29880 B09216.144;30045 B09216.119;30185 B09216.94;33600 B09216.132;33769 B09216.95;34122 B09216.120;34318 B09216.96;29787 B09216.139;29880 B09216.145;30045 B09216.123;30185 B09216.102;33600 B09216.134;33769 B09216.103;34122 B09216.124;34318 B09216.104;36184 B09216.140;36231 B09216.158;36304 B09216.127;36360 B09216.159;36470 B09216.136;36542 B09216.111;36604 B09216.128;36654 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-179625) 33554432, degreeTerms% "07930 1;07931 -1;24824 -1;25029 -1;25402 -1;25542 -1;27873 -1;28037 -1;29285 -1;29587 -1;29787 -1;29880 -1;30045 -1;30185 -1;33600 -1;33769 -1;34122 -1;34318 -1;35014 -1;35107 -1;35305 -1;35417 -1;35786 -1;35838 -1;36047 -1;36109 -1;36184 -1;36231 -1;36304 -1;36360 -1;36470 -1;36542 -1;36604 -1;36654 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07931 B09216.141;24824 B09216.142;25029 B09216.89;25402 B09216.117;25542 B09216.90;27873 B09216.131;28037 B09216.156;29285 B09216.118;29587 B09216.92;29787 B09216.138;29880 B09216.144;30045 B09216.119;30185 B09216.94;33600 B09216.132;33769 B09216.95;34122 B09216.120;34318 B09216.96;35014 B09216.143;35107 B09216.105;35305 B09216.125;35417 B09216.106;35786 B09216.135;35838 B09216.107;36047 B09216.126;36109 B09216.108;36184 B09216.140;36231 B09216.158;36304 B09216.127;36360 B09216.159;36470 B09216.136;36542 B09216.111;36604 B09216.128;36654 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-179625) 33554432, degreeTerms% "07930 1;07931 -1;24824 -1;25029 -1;25402 -1;25542 -1;27873 -1;28037 -1;29285 -1;29587 -1;29787 -1;29880 -1;30045 -1;30185 -1;33600 -1;33769 -1;34122 -1;34318 -1;35014 -1;35107 -1;35305 -1;35417 -1;35786 -1;35838 -1;36047 -1;36109 -1;36184 -1;36231 -1;36304 -1;36360 -1;36470 -1;36542 -1;36604 -1;36654 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (159539) 33554432, degreeTerms% "07936 1;07942 -1;17210 -1;17603 -1;19985 -1;20614 -1;20335 -1;20738 -1;23883 -1;24067 -1;25030 -1;25543 -1;28040 -1;29589 -1;29881 -1;30186 -1;33770 -1;34319 -1;25031 -1;25544 -1;28041 -1;29590 -1;29882 -1;30187 -1;33771 -1;34320 -1;35108 -1;35418 -1;35839 -1;36110 -1;36232 -1;36361 -1;36543 -1;36655 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07942 B09216.80;17210 B09216.81;17603 B09216.82;19985 B09216.155;20614 B09216.84;20335 B09216.85;20738 B09216.86;23883 B09216.87;24067 B09216.88;25030 B09216.89;25543 B09216.90;28040 B09216.156;29589 B09216.92;29881 B09216.144;30186 B09216.94;33770 B09216.95;34319 B09216.96;25031 B09216.97;25544 B09216.98;28041 B09216.157;29590 B09216.100;29882 B09216.145;30187 B09216.102;33771 B09216.103;34320 B09216.104;35108 B09216.105;35418 B09216.106;35839 B09216.107;36110 B09216.108;36232 B09216.158;36361 B09216.159;36543 B09216.111;36655 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (74041) 67108864, degreeTerms% "07936 1;07941 -1;17370 -1;17603 -1;20446 -1;20614 -1;20529 -1;20738 -1;23994 -1;24067 -1;25403 -1;25543 -1;29287 -1;29589 -1;30046 -1;30186 -1;34123 -1;34319 -1;25405 -1;25544 -1;29288 -1;29590 -1;30047 -1;30187 -1;34124 -1;34320 -1;35306 -1;35418 -1;36048 -1;36110 -1;36305 -1;36361 -1;36605 -1;36655 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07941 B09216.80;17370 B09216.113;17603 B09216.82;20446 B09216.114;20614 B09216.84;20529 B09216.115;20738 B09216.86;23994 B09216.116;24067 B09216.88;25403 B09216.117;25543 B09216.90;29287 B09216.118;29589 B09216.92;30046 B09216.119;30186 B09216.94;34123 B09216.120;34319 B09216.96;25405 B09216.121;25544 B09216.98;29288 B09216.122;29590 B09216.100;30047 B09216.123;30187 B09216.102;34124 B09216.124;34320 B09216.104;35306 B09216.125;35418 B09216.106;36048 B09216.126;36110 B09216.108;36305 B09216.127;36361 B09216.159;36605 B09216.128;36655 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (101671) 33554432, degreeTerms% "07936 1;07940 -1;19473 -1;19985 -1;20446 -1;20614 -1;23741 -1;23883 -1;23994 -1;24067 -1;27876 -1;28040 -1;29287 -1;29589 -1;33601 -1;33770 -1;34123 -1;34319 -1;27877 -1;28041 -1;29288 -1;29590 -1;33602 -1;33771 -1;34124 -1;34320 -1;35787 -1;35839 -1;36048 -1;36110 -1;36471 -1;36543 -1;36605 -1;36655 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07940 B09216.80;19473 B09216.129;19985 B09216.155;20446 B09216.114;20614 B09216.84;23741 B09216.130;23883 B09216.87;23994 B09216.116;24067 B09216.88;27876 B09216.131;28040 B09216.156;29287 B09216.118;29589 B09216.92;33601 B09216.132;33770 B09216.95;34123 B09216.120;34319 B09216.96;27877 B09216.133;28041 B09216.157;29288 B09216.122;29590 B09216.100;33602 B09216.134;33771 B09216.103;34124 B09216.124;34320 B09216.104;35787 B09216.135;35839 B09216.107;36048 B09216.126;36110 B09216.108;36471 B09216.136;36543 B09216.111;36605 B09216.128;36655 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (110855) 33554432, degreeTerms% "07936 1;07939 -1;20082 -1;20335 -1;20529 -1;20738 -1;23741 -1;23883 -1;23994 -1;24067 -1;29786 -1;29881 -1;30046 -1;30186 -1;33601 -1;33770 -1;34123 -1;34319 -1;29788 -1;29882 -1;30047 -1;30187 -1;33602 -1;33771 -1;34124 -1;34320 -1;36185 -1;36232 -1;36305 -1;36361 -1;36471 -1;36543 -1;36605 -1;36655 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07939 B09216.80;20082 B09216.137;20335 B09216.85;20529 B09216.115;20738 B09216.86;23741 B09216.130;23883 B09216.87;23994 B09216.116;24067 B09216.88;29786 B09216.138;29881 B09216.144;30046 B09216.119;30186 B09216.94;33601 B09216.132;33770 B09216.95;34123 B09216.120;34319 B09216.96;29788 B09216.139;29882 B09216.145;30047 B09216.123;30187 B09216.102;33602 B09216.134;33771 B09216.103;34124 B09216.124;34320 B09216.104;36185 B09216.140;36232 B09216.158;36305 B09216.127;36361 B09216.159;36471 B09216.136;36543 B09216.111;36605 B09216.128;36655 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-111209) 33554432, degreeTerms% "07936 1;07938 -1;24823 -1;25030 -1;25403 -1;25543 -1;27876 -1;28040 -1;29287 -1;29589 -1;29786 -1;29881 -1;30046 -1;30186 -1;33601 -1;33770 -1;34123 -1;34319 -1;35015 -1;35108 -1;35306 -1;35418 -1;35787 -1;35839 -1;36048 -1;36110 -1;36185 -1;36232 -1;36305 -1;36361 -1;36471 -1;36543 -1;36605 -1;36655 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07938 B09216.80;24823 B09216.142;25030 B09216.89;25403 B09216.117;25543 B09216.90;27876 B09216.131;28040 B09216.156;29287 B09216.118;29589 B09216.92;29786 B09216.138;29881 B09216.144;30046 B09216.119;30186 B09216.94;33601 B09216.132;33770 B09216.95;34123 B09216.120;34319 B09216.96;35015 B09216.143;35108 B09216.105;35306 B09216.125;35418 B09216.106;35787 B09216.135;35839 B09216.107;36048 B09216.126;36110 B09216.108;36185 B09216.140;36232 B09216.158;36305 B09216.127;36361 B09216.159;36471 B09216.136;36543 B09216.111;36605 B09216.128;36655 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-373689) 16777216, degreeTerms% "07936 1;07937 -1;24825 -1;25031 -1;25405 -1;25544 -1;27877 -1;28041 -1;29288 -1;29590 -1;29788 -1;29882 -1;30047 -1;30187 -1;33602 -1;33771 -1;34124 -1;34320 -1;35015 -1;35108 -1;35306 -1;35418 -1;35787 -1;35839 -1;36048 -1;36110 -1;36185 -1;36232 -1;36305 -1;36361 -1;36471 -1;36543 -1;36605 -1;36655 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07937 B09216.80;24825 B09216.148;25031 B09216.97;25405 B09216.121;25544 B09216.98;27877 B09216.133;28041 B09216.157;29288 B09216.122;29590 B09216.100;29788 B09216.139;29882 B09216.145;30047 B09216.123;30187 B09216.102;33602 B09216.134;33771 B09216.103;34124 B09216.124;34320 B09216.104;35015 B09216.143;35108 B09216.105;35306 B09216.125;35418 B09216.106;35787 B09216.135;35839 B09216.107;36048 B09216.126;36110 B09216.108;36185 B09216.140;36232 B09216.158;36305 B09216.127;36361 B09216.159;36471 B09216.136;36543 B09216.111;36605 B09216.128;36655 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-385297) 67108864, degreeTerms% "07943 1;07948 -1;17211 -1;17604 -1;19984 -1;20616 -1;20336 -1;20739 -1;23884 -1;24069 -1;25032 -2;25545 -2;28039 -2;29592 -2;29885 -2;30190 -2;33775 -2;34324 -2;35110 -1;35420 -1;35840 -1;36111 -1;36233 -1;36362 -1;36544 -1;36656 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07948 B09216.80;17211 B09216.81;17604 B09216.82;19984 B09216.155;20616 B09216.84;20336 B09216.85;20739 B09216.86;23884 B09216.87;24069 B09216.88;25032 B09216.89;25545 B09216.90;28039 B09216.156;29592 B09216.92;29885 B09216.144;30190 B09216.94;33775 B09216.95;34324 B09216.96;25032 B09216.97;25545 B09216.98;28039 B09216.157;29592 B09216.100;29885 B09216.145;30190 B09216.102;33775 B09216.103;34324 B09216.104;35110 B09216.105;35420 B09216.106;35840 B09216.107;36111 B09216.108;36233 B09216.158;36362 B09216.159;36544 B09216.111;36656 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-593887) 33554432, degreeTerms% "07943 1;07947 -1;17383 -1;17604 -1;20448 -1;20616 -1;20541 -1;20739 -1;23996 -1;24069 -1;25406 -2;25545 -2;29290 -2;29592 -2;30050 -2;30190 -2;34128 -2;34324 -2;35308 -1;35420 -1;36051 -1;36111 -1;36308 -1;36362 -1;36606 -1;36656 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07947 B09216.80;17383 B09216.113;17604 B09216.82;20448 B09216.114;20616 B09216.84;20541 B09216.115;20739 B09216.86;23996 B09216.116;24069 B09216.88;25406 B09216.117;25545 B09216.90;29290 B09216.118;29592 B09216.92;30050 B09216.119;30190 B09216.94;34128 B09216.120;34324 B09216.96;25406 B09216.121;25545 B09216.98;29290 B09216.122;29592 B09216.100;30050 B09216.123;30190 B09216.102;34128 B09216.124;34324 B09216.104;35308 B09216.125;35420 B09216.106;36051 B09216.126;36111 B09216.108;36308 B09216.127;36362 B09216.159;36606 B09216.128;36656 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-373495) 33554432, degreeTerms% "07943 1;07946 -1;19468 -1;19984 -1;20448 -1;20616 -1;23742 -1;23884 -1;23996 -1;24069 -1;27875 -2;28039 -2;29290 -2;29592 -2;33606 -2;33775 -2;34128 -2;34324 -2;35790 -1;35840 -1;36051 -1;36111 -1;36472 -1;36544 -1;36606 -1;36656 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07946 B09216.80;19468 B09216.129;19984 B09216.155;20448 B09216.114;20616 B09216.84;23742 B09216.130;23884 B09216.87;23996 B09216.116;24069 B09216.88;27875 B09216.131;28039 B09216.156;29290 B09216.118;29592 B09216.92;33606 B09216.132;33775 B09216.95;34128 B09216.120;34324 B09216.96;27875 B09216.133;28039 B09216.157;29290 B09216.122;29592 B09216.100;33606 B09216.134;33775 B09216.103;34128 B09216.124;34324 B09216.104;35790 B09216.135;35840 B09216.107;36051 B09216.126;36111 B09216.108;36472 B09216.136;36544 B09216.111;36606 B09216.128;36656 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-655355) 67108864, degreeTerms% "07943 1;07945 -1;20083 -1;20336 -1;20541 -1;20739 -1;23742 -1;23884 -1;23996 -1;24069 -1;29790 -2;29885 -2;30050 -2;30190 -2;33606 -2;33775 -2;34128 -2;34324 -2;36188 -1;36233 -1;36308 -1;36362 -1;36472 -1;36544 -1;36606 -1;36656 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07945 B09216.80;20083 B09216.137;20336 B09216.85;20541 B09216.115;20739 B09216.86;23742 B09216.130;23884 B09216.87;23996 B09216.116;24069 B09216.88;29790 B09216.138;29885 B09216.144;30050 B09216.119;30190 B09216.94;33606 B09216.132;33775 B09216.95;34128 B09216.120;34324 B09216.96;29790 B09216.139;29885 B09216.145;30050 B09216.123;30190 B09216.102;33606 B09216.134;33775 B09216.103;34128 B09216.124;34324 B09216.104;36188 B09216.140;36233 B09216.158;36308 B09216.127;36362 B09216.159;36472 B09216.136;36544 B09216.111;36606 B09216.128;36656 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (284667) 67108864, degreeTerms% "07943 1;07944 -1;24827 -1;25032 -1;25406 -1;25545 -1;27875 -1;28039 -1;29290 -1;29592 -1;29790 -1;29885 -1;30050 -1;30190 -1;33606 -1;33775 -1;34128 -1;34324 -1;35017 -1;35110 -1;35308 -1;35420 -1;35790 -1;35840 -1;36051 -1;36111 -1;36188 -1;36233 -1;36308 -1;36362 -1;36472 -1;36544 -1;36606 -1;36656 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07944 B09216.141;24827 B09216.142;25032 B09216.89;25406 B09216.117;25545 B09216.90;27875 B09216.131;28039 B09216.156;29290 B09216.118;29592 B09216.92;29790 B09216.138;29885 B09216.144;30050 B09216.119;30190 B09216.94;33606 B09216.132;33775 B09216.95;34128 B09216.120;34324 B09216.96;35017 B09216.143;35110 B09216.105;35308 B09216.125;35420 B09216.106;35790 B09216.135;35840 B09216.107;36051 B09216.126;36111 B09216.108;36188 B09216.140;36233 B09216.158;36308 B09216.127;36362 B09216.159;36472 B09216.136;36544 B09216.111;36606 B09216.128;36656 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (284667) 67108864, degreeTerms% "07943 1;07944 -1;24827 -1;25032 -1;25406 -1;25545 -1;27875 -1;28039 -1;29290 -1;29592 -1;29790 -1;29885 -1;30050 -1;30190 -1;33606 -1;33775 -1;34128 -1;34324 -1;35017 -1;35110 -1;35308 -1;35420 -1;35790 -1;35840 -1;36051 -1;36111 -1;36188 -1;36233 -1;36308 -1;36362 -1;36472 -1;36544 -1;36606 -1;36656 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-732259) 67108864, degreeTerms% "07949 1;07954 -1;17212 -1;17605 -1;19986 -1;20625 -1;20323 -1;20727 -1;23886 -1;24071 -1;25034 -2;25557 -2;28053 -2;29615 -2;29866 -2;30170 -2;33776 -2;34325 -2;35111 -1;35421 -1;35841 -1;36112 -1;36226 -1;36354 -1;36545 -1;36657 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07954 B09216.80;17212 B09216.81;17605 B09216.82;19986 B09216.83;20625 B09216.84;20323 B09216.85;20727 B09216.86;23886 B09216.87;24071 B09216.88;25034 B09216.146;25557 B09216.90;28053 B09216.91;29615 B09216.92;29866 B09216.93;30170 B09216.94;33776 B09216.95;34325 B09216.96;25034 B09216.147;25557 B09216.98;28053 B09216.99;29615 B09216.100;29866 B09216.101;30170 B09216.102;33776 B09216.103;34325 B09216.104;35111 B09216.105;35421 B09216.106;35841 B09216.107;36112 B09216.108;36226 B09216.109;36354 B09216.110;36545 B09216.111;36657 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-29779) 33554432, degreeTerms% "07949 1;07953 -1;17384 -1;17605 -1;20449 -1;20625 -1;20534 -1;20727 -1;23998 -1;24071 -1;25416 -2;25557 -2;29302 -2;29615 -2;30031 -2;30170 -2;34129 -2;34325 -2;35309 -1;35421 -1;36052 -1;36112 -1;36292 -1;36354 -1;36607 -1;36657 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07953 B09216.80;17384 B09216.113;17605 B09216.82;20449 B09216.114;20625 B09216.84;20534 B09216.115;20727 B09216.86;23998 B09216.116;24071 B09216.88;25416 B09216.117;25557 B09216.90;29302 B09216.118;29615 B09216.92;30031 B09216.119;30170 B09216.94;34129 B09216.120;34325 B09216.96;25416 B09216.121;25557 B09216.98;29302 B09216.122;29615 B09216.100;30031 B09216.123;30170 B09216.102;34129 B09216.124;34325 B09216.104;35309 B09216.125;35421 B09216.106;36052 B09216.126;36112 B09216.108;36292 B09216.127;36354 B09216.110;36607 B09216.128;36657 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-714261) 67108864, degreeTerms% "07949 1;07952 -1;19501 -1;19986 -1;20449 -1;20625 -1;23745 -1;23886 -1;23998 -1;24071 -1;27906 -2;28053 -2;29302 -2;29615 -2;33607 -2;33776 -2;34129 -2;34325 -2;35791 -1;35841 -1;36052 -1;36112 -1;36473 -1;36545 -1;36607 -1;36657 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07952 B09216.80;19501 B09216.129;19986 B09216.83;20449 B09216.114;20625 B09216.84;23745 B09216.130;23886 B09216.87;23998 B09216.116;24071 B09216.88;27906 B09216.131;28053 B09216.91;29302 B09216.118;29615 B09216.92;33607 B09216.132;33776 B09216.95;34129 B09216.120;34325 B09216.96;27906 B09216.133;28053 B09216.99;29302 B09216.122;29615 B09216.100;33607 B09216.134;33776 B09216.103;34129 B09216.124;34325 B09216.104;35791 B09216.135;35841 B09216.107;36052 B09216.126;36112 B09216.108;36473 B09216.136;36545 B09216.111;36607 B09216.128;36657 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-869999) 67108864, degreeTerms% "07949 1;07951 -1;20072 -1;20323 -1;20534 -1;20727 -1;23745 -1;23886 -1;23998 -1;24071 -1;29765 -2;29866 -2;30031 -2;30170 -2;33607 -2;33776 -2;34129 -2;34325 -2;36174 -1;36226 -1;36292 -1;36354 -1;36473 -1;36545 -1;36607 -1;36657 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07951 B09216.80;20072 B09216.137;20323 B09216.85;20534 B09216.115;20727 B09216.86;23745 B09216.130;23886 B09216.87;23998 B09216.116;24071 B09216.88;29765 B09216.138;29866 B09216.93;30031 B09216.119;30170 B09216.94;33607 B09216.132;33776 B09216.95;34129 B09216.120;34325 B09216.96;29765 B09216.139;29866 B09216.101;30031 B09216.123;30170 B09216.102;33607 B09216.134;33776 B09216.103;34129 B09216.124;34325 B09216.104;36174 B09216.140;36226 B09216.109;36292 B09216.127;36354 B09216.110;36473 B09216.136;36545 B09216.111;36607 B09216.128;36657 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-963887) 67108864, degreeTerms% "07949 1;07950 -1;24828 -1;25034 -1;25416 -1;25557 -1;27906 -1;28053 -1;29302 -1;29615 -1;29765 -1;29866 -1;30031 -1;30170 -1;33607 -1;33776 -1;34129 -1;34325 -1;35018 -1;35111 -1;35309 -1;35421 -1;35791 -1;35841 -1;36052 -1;36112 -1;36174 -1;36226 -1;36292 -1;36354 -1;36473 -1;36545 -1;36607 -1;36657 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07950 B09216.141;24828 B09216.142;25034 B09216.146;25416 B09216.117;25557 B09216.90;27906 B09216.131;28053 B09216.91;29302 B09216.118;29615 B09216.92;29765 B09216.138;29866 B09216.93;30031 B09216.119;30170 B09216.94;33607 B09216.132;33776 B09216.95;34129 B09216.120;34325 B09216.96;35018 B09216.143;35111 B09216.105;35309 B09216.125;35421 B09216.106;35791 B09216.135;35841 B09216.107;36052 B09216.126;36112 B09216.108;36174 B09216.140;36226 B09216.109;36292 B09216.127;36354 B09216.110;36473 B09216.136;36545 B09216.111;36607 B09216.128;36657 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-963887) 67108864, degreeTerms% "07949 1;07950 -1;24828 -1;25034 -1;25416 -1;25557 -1;27906 -1;28053 -1;29302 -1;29615 -1;29765 -1;29866 -1;30031 -1;30170 -1;33607 -1;33776 -1;34129 -1;34325 -1;35018 -1;35111 -1;35309 -1;35421 -1;35791 -1;35841 -1;36052 -1;36112 -1;36174 -1;36226 -1;36292 -1;36354 -1;36473 -1;36545 -1;36607 -1;36657 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-378543) 33554432, degreeTerms% "07955 1;07961 -1;17213 -1;17606 -1;19988 -1;20626 -1;20326 -1;20729 -1;23888 -1;24072 -1;25026 -1;25549 -1;28046 -1;29606 -1;29868 -1;30172 -1;33777 -1;34326 -1;25036 -1;25558 -1;28054 -1;29616 -1;29870 -1;30173 -1;33778 -1;34327 -1;35112 -1;35422 -1;35842 -1;36113 -1;36228 -1;36356 -1;36546 -1;36658 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07961 B09216.80;17213 B09216.81;17606 B09216.82;19988 B09216.83;20626 B09216.84;20326 B09216.85;20729 B09216.86;23888 B09216.87;24072 B09216.88;25026 B09216.146;25549 B09216.90;28046 B09216.156;29606 B09216.92;29868 B09216.93;30172 B09216.94;33777 B09216.95;34326 B09216.96;25036 B09216.147;25558 B09216.98;28054 B09216.99;29616 B09216.100;29870 B09216.101;30173 B09216.102;33778 B09216.103;34327 B09216.104;35112 B09216.105;35422 B09216.106;35842 B09216.107;36113 B09216.108;36228 B09216.109;36356 B09216.110;36546 B09216.111;36658 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-665119) 67108864, degreeTerms% "07955 1;07960 -1;17385 -1;17606 -1;20450 -1;20626 -1;20536 -1;20729 -1;23999 -1;24072 -1;25409 -1;25549 -1;29293 -1;29606 -1;30033 -1;30172 -1;34130 -1;34326 -1;25417 -1;25558 -1;29303 -1;29616 -1;30034 -1;30173 -1;34131 -1;34327 -1;35310 -1;35422 -1;36053 -1;36113 -1;36294 -1;36356 -1;36608 -1;36658 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07960 B09216.80;17385 B09216.113;17606 B09216.82;20450 B09216.114;20626 B09216.84;20536 B09216.115;20729 B09216.86;23999 B09216.116;24072 B09216.88;25409 B09216.117;25549 B09216.90;29293 B09216.118;29606 B09216.92;30033 B09216.119;30172 B09216.94;34130 B09216.120;34326 B09216.96;25417 B09216.121;25558 B09216.98;29303 B09216.122;29616 B09216.100;30034 B09216.123;30173 B09216.102;34131 B09216.124;34327 B09216.104;35310 B09216.125;35422 B09216.106;36053 B09216.126;36113 B09216.108;36294 B09216.127;36356 B09216.110;36608 B09216.128;36658 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-852253) 67108864, degreeTerms% "07955 1;07959 -1;19498 -1;19988 -1;20450 -1;20626 -1;23746 -1;23888 -1;23999 -1;24072 -1;27891 -1;28046 -1;29293 -1;29606 -1;33608 -1;33777 -1;34130 -1;34326 -1;27899 -1;28054 -1;29303 -1;29616 -1;33609 -1;33778 -1;34131 -1;34327 -1;35792 -1;35842 -1;36053 -1;36113 -1;36474 -1;36546 -1;36608 -1;36658 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07959 B09216.80;19498 B09216.129;19988 B09216.83;20450 B09216.114;20626 B09216.84;23746 B09216.130;23888 B09216.87;23999 B09216.116;24072 B09216.88;27891 B09216.131;28046 B09216.156;29293 B09216.118;29606 B09216.92;33608 B09216.132;33777 B09216.95;34130 B09216.120;34326 B09216.96;27899 B09216.133;28054 B09216.99;29303 B09216.122;29616 B09216.100;33609 B09216.134;33778 B09216.103;34131 B09216.124;34327 B09216.104;35792 B09216.135;35842 B09216.107;36053 B09216.126;36113 B09216.108;36474 B09216.136;36546 B09216.111;36608 B09216.128;36658 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09392
end
