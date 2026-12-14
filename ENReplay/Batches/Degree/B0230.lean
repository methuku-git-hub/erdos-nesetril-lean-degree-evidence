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
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14592
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P063
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-160555) 67108864, degreeTerms% "12450 1;12452 -1;24314 -1;25279 -1;31654 -1;32468 -1;32565 -1;34836 -1;38396 -1;38662 -1;32582 -1;34844 -1;38397 -1;38664 -1;43777 -1;43799 -1;44051 -1;44108 -1;31682 -1;32488 -1;44832 -1;44875 -1;38407 -1;38675 -1;44967 -1;45021 -1;38416 -1;38692 -1;44968 -1;45022 -1;44059 -1;44123 -1;45066 -1;45090 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12452 B14592.188;24314 B14592.189;25279 B14592.128;31654 B14592.158;32468 B14592.129;32565 B14592.174;34836 B14592.130;38396 B14592.159;38662 B14592.131;32582 B14592.190;34844 B14592.136;38397 B14592.162;38664 B14592.137;43777 B14592.176;43799 B14592.138;44051 B14592.163;44108 B14592.139;31682 B14592.182;32488 B14592.144;44832 B14592.166;44875 B14592.186;38407 B14592.178;38675 B14592.146;44967 B14592.167;45021 B14592.147;38416 B14592.184;38692 B14592.152;44968 B14592.170;45022 B14592.153;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-157629) 8388608, degreeTerms% "12450 1;12451 -1;23234 -1;23597 -1;43822 -1;44797 -1;31676 -1;32479 -1;44825 -1;44868 -1;31682 -2;32488 -2;44832 -2;44875 -2;38407 -2;38675 -2;44967 -2;45021 -2;38416 -1;38692 -1;44968 -1;45022 -1;44059 -1;44123 -1;45066 -1;45090 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12451 B14592.123;23234 B14592.181;23597 B14592.140;43822 B14592.164;44797 B14592.141;31676 B14592.177;32479 B14592.142;44825 B14592.165;44868 B14592.185;31682 B14592.182;32488 B14592.144;44832 B14592.166;44875 B14592.186;38407 B14592.178;38675 B14592.146;44967 B14592.167;45021 B14592.147;31682 B14592.183;32488 B14592.148;44832 B14592.168;44875 B14592.187;38407 B14592.179;38675 B14592.150;44967 B14592.169;45021 B14592.151;38416 B14592.184;38692 B14592.152;44968 B14592.170;45022 B14592.153;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1217663) 67108864, degreeTerms% "12456 1;12459 -1;21735 -1;23592 -2;25280 -3;32470 -6;34843 -3;38665 -6;43800 -1;44109 -2;44796 -1;44876 -3;45023 -3;45091 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12459 B14592.123;21735 B14592.124;23592 B14592.125;25280 B14592.126;32470 B14592.127;25280 B14592.128;32470 B14592.129;34843 B14592.130;38665 B14592.131;25280 B14592.132;32470 B14592.133;34843 B14592.134;38665 B14592.135;34843 B14592.136;38665 B14592.137;43800 B14592.138;44109 B14592.139;23592 B14592.140;44796 B14592.141;32470 B14592.142;44876 B14592.143;32470 B14592.144;44876 B14592.145;38665 B14592.146;45023 B14592.147;32470 B14592.148;44876 B14592.149;38665 B14592.150;45023 B14592.151;38665 B14592.152;45023 B14592.153;44109 B14592.154;45091 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5101) 1048576, degreeTerms% "12456 1;12457 -1;23221 -1;23592 -1;31655 -3;32470 -3;38398 -3;38665 -3;44052 -1;44109 -1;43820 -1;44796 -1;44841 -3;44876 -3;44969 -3;45023 -3;45067 -1;45091 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12457 B14592.191;23221 B14592.156;23592 B14592.125;31655 B14592.157;32470 B14592.127;31655 B14592.158;32470 B14592.129;38398 B14592.159;38665 B14592.131;31655 B14592.160;32470 B14592.133;38398 B14592.161;38665 B14592.135;38398 B14592.162;38665 B14592.137;44052 B14592.163;44109 B14592.139;43820 B14592.164;44796 B14592.141;44841 B14592.165;44876 B14592.143;44841 B14592.166;44876 B14592.145;44969 B14592.167;45023 B14592.147;44841 B14592.168;44876 B14592.149;44969 B14592.169;45023 B14592.151;44969 B14592.170;45023 B14592.153;45067 B14592.171;45091 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (70769) 67108864, degreeTerms% "12456 1;12458 -1;24315 -1;25280 -1;31655 -2;32470 -2;32581 -2;34843 -2;38398 -4;38665 -4;43778 -1;43800 -1;44052 -2;44109 -2;44841 -1;44876 -1;44969 -2;45023 -2;45067 -1;45091 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12458 B14592.172;24315 B14592.173;25280 B14592.126;31655 B14592.157;32470 B14592.127;32581 B14592.174;34843 B14592.130;38398 B14592.159;38665 B14592.131;32581 B14592.175;34843 B14592.134;38398 B14592.161;38665 B14592.135;43778 B14592.176;43800 B14592.138;44052 B14592.163;44109 B14592.139;31655 B14592.177;32470 B14592.142;44841 B14592.165;44876 B14592.143;38398 B14592.178;38665 B14592.146;44969 B14592.167;45023 B14592.147;38398 B14592.179;38665 B14592.150;44969 B14592.169;45023 B14592.151;44052 B14592.180;44109 B14592.154;45067 B14592.171;45091 B14592.155"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (70769) 67108864, degreeTerms% "12456 1;12458 -1;24315 -1;25280 -1;31655 -2;32470 -2;32581 -2;34843 -2;38398 -4;38665 -4;43778 -1;43800 -1;44052 -2;44109 -2;44841 -1;44876 -1;44969 -2;45023 -2;45067 -1;45091 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (70769) 67108864, degreeTerms% "12456 1;12458 -1;24315 -1;25280 -1;31655 -2;32470 -2;32581 -2;34843 -2;38398 -4;38665 -4;43778 -1;43800 -1;44052 -2;44109 -2;44841 -1;44876 -1;44969 -2;45023 -2;45067 -1;45091 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5101) 1048576, degreeTerms% "12456 1;12457 -1;23221 -1;23592 -1;43820 -1;44796 -1;31655 -3;32470 -3;44841 -3;44876 -3;38398 -3;38665 -3;44969 -3;45023 -3;44052 -1;44109 -1;45067 -1;45091 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12457 B14592.191;23221 B14592.156;23592 B14592.125;31655 B14592.157;32470 B14592.127;31655 B14592.158;32470 B14592.129;38398 B14592.159;38665 B14592.131;31655 B14592.160;32470 B14592.133;38398 B14592.161;38665 B14592.135;38398 B14592.162;38665 B14592.137;44052 B14592.163;44109 B14592.139;43820 B14592.164;44796 B14592.141;44841 B14592.165;44876 B14592.143;44841 B14592.166;44876 B14592.145;44969 B14592.167;45023 B14592.147;44841 B14592.168;44876 B14592.149;44969 B14592.169;45023 B14592.151;44969 B14592.170;45023 B14592.153;45067 B14592.171;45091 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-399561) 33554432, degreeTerms% "12460 1;12464 -1;21737 -1;23593 -1;25284 -3;32472 -3;34847 -3;38667 -3;43801 -1;44111 -1;23603 -1;44798 -1;32504 -3;44880 -3;38700 -3;45027 -3;44132 -1;45095 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12464 B14592.123;21737 B14592.124;23593 B14592.125;25284 B14592.126;32472 B14592.127;25284 B14592.128;32472 B14592.129;34847 B14592.130;38667 B14592.131;25284 B14592.132;32472 B14592.133;34847 B14592.134;38667 B14592.135;34847 B14592.136;38667 B14592.137;43801 B14592.138;44111 B14592.139;23603 B14592.140;44798 B14592.141;32504 B14592.142;44880 B14592.143;32504 B14592.144;44880 B14592.145;38700 B14592.146;45027 B14592.147;32504 B14592.148;44880 B14592.149;38700 B14592.150;45027 B14592.151;38700 B14592.152;45027 B14592.153;44132 B14592.154;45095 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-252891) 33554432, degreeTerms% "12460 1;12463 -1;23218 -1;23593 -1;31652 -3;32472 -3;38400 -3;38667 -3;44054 -1;44111 -1;43814 -1;44798 -1;44847 -3;44880 -3;44973 -3;45027 -3;45071 -1;45095 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12463 B14592.123;23218 B14592.156;23593 B14592.125;31652 B14592.157;32472 B14592.127;31652 B14592.158;32472 B14592.129;38400 B14592.159;38667 B14592.131;31652 B14592.160;32472 B14592.133;38400 B14592.161;38667 B14592.135;38400 B14592.162;38667 B14592.137;44054 B14592.163;44111 B14592.139;43814 B14592.164;44798 B14592.141;44847 B14592.165;44880 B14592.143;44847 B14592.166;44880 B14592.145;44973 B14592.167;45027 B14592.147;44847 B14592.168;44880 B14592.149;44973 B14592.169;45027 B14592.151;44973 B14592.170;45027 B14592.153;45071 B14592.171;45095 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-56843) 33554432, degreeTerms% "12460 1;12462 -1;24316 -1;25284 -1;31652 -1;32472 -1;32583 -2;34847 -2;38400 -2;38667 -2;43779 -1;43801 -1;44054 -1;44111 -1;31670 -1;32504 -1;44847 -1;44880 -1;38424 -2;38700 -2;44973 -2;45027 -2;44068 -1;44132 -1;45071 -1;45095 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12462 B14592.172;24316 B14592.173;25284 B14592.126;31652 B14592.157;32472 B14592.127;32583 B14592.174;34847 B14592.130;38400 B14592.159;38667 B14592.131;32583 B14592.175;34847 B14592.134;38400 B14592.161;38667 B14592.135;43779 B14592.176;43801 B14592.138;44054 B14592.163;44111 B14592.139;31670 B14592.177;32504 B14592.142;44847 B14592.165;44880 B14592.143;38424 B14592.178;38700 B14592.146;44973 B14592.167;45027 B14592.147;38424 B14592.179;38700 B14592.150;44973 B14592.169;45027 B14592.151;44068 B14592.180;44132 B14592.154;45071 B14592.171;45095 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-56843) 33554432, degreeTerms% "12460 1;12462 -1;24316 -1;25284 -1;31652 -1;32472 -1;32583 -2;34847 -2;38400 -2;38667 -2;43779 -1;43801 -1;44054 -1;44111 -1;31670 -1;32504 -1;44847 -1;44880 -1;38424 -2;38700 -2;44973 -2;45027 -2;44068 -1;44132 -1;45071 -1;45095 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-56843) 33554432, degreeTerms% "12460 1;12462 -1;24316 -1;25284 -1;31652 -1;32472 -1;32583 -2;34847 -2;38400 -2;38667 -2;43779 -1;43801 -1;44054 -1;44111 -1;31670 -1;32504 -1;44847 -1;44880 -1;38424 -2;38700 -2;44973 -2;45027 -2;44068 -1;44132 -1;45071 -1;45095 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-184749) 16777216, degreeTerms% "12460 1;12461 -1;23226 -1;23603 -1;43814 -1;44798 -1;31670 -3;32504 -3;44847 -3;44880 -3;38424 -3;38700 -3;44973 -3;45027 -3;44068 -1;44132 -1;45071 -1;45095 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12461 B14592.123;23226 B14592.181;23603 B14592.140;43814 B14592.164;44798 B14592.141;31670 B14592.177;32504 B14592.142;44847 B14592.165;44880 B14592.143;31670 B14592.182;32504 B14592.144;44847 B14592.166;44880 B14592.145;38424 B14592.178;38700 B14592.146;44973 B14592.167;45027 B14592.147;31670 B14592.183;32504 B14592.148;44847 B14592.168;44880 B14592.149;38424 B14592.179;38700 B14592.150;44973 B14592.169;45027 B14592.151;38424 B14592.184;38700 B14592.152;44973 B14592.170;45027 B14592.153;44068 B14592.180;44132 B14592.154;45071 B14592.171;45095 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-365381) 33554432, degreeTerms% "12465 1;12470 -1;21738 -1;23594 -1;25282 -2;32473 -2;34845 -1;38668 -1;25285 -1;32475 -1;34846 -2;38670 -2;43802 -1;44113 -1;23605 -1;44800 -1;32505 -2;44881 -2;38701 -1;45028 -1;32507 -1;44882 -1;38703 -2;45029 -2;44134 -1;45096 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12470 B14592.123;21738 B14592.124;23594 B14592.125;25282 B14592.126;32473 B14592.127;25282 B14592.128;32473 B14592.129;34845 B14592.130;38668 B14592.131;25285 B14592.132;32475 B14592.133;34846 B14592.134;38670 B14592.135;34846 B14592.136;38670 B14592.137;43802 B14592.138;44113 B14592.139;23605 B14592.140;44800 B14592.141;32505 B14592.142;44881 B14592.143;32505 B14592.144;44881 B14592.145;38701 B14592.146;45028 B14592.147;32507 B14592.148;44882 B14592.149;38703 B14592.150;45029 B14592.151;38703 B14592.152;45029 B14592.153;44134 B14592.154;45096 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-945547) 67108864, degreeTerms% "12465 1;12469 -1;23222 -1;23594 -1;31656 -2;32473 -2;38401 -1;38668 -1;31658 -1;32475 -1;38403 -2;38670 -2;44056 -1;44113 -1;43823 -1;44800 -1;44842 -2;44881 -2;44974 -1;45028 -1;44844 -1;44882 -1;44975 -2;45029 -2;45072 -1;45096 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12469 B14592.123;23222 B14592.156;23594 B14592.125;31656 B14592.157;32473 B14592.127;31656 B14592.158;32473 B14592.129;38401 B14592.159;38668 B14592.131;31658 B14592.160;32475 B14592.133;38403 B14592.161;38670 B14592.135;38403 B14592.162;38670 B14592.137;44056 B14592.163;44113 B14592.139;43823 B14592.164;44800 B14592.141;44842 B14592.165;44881 B14592.143;44842 B14592.166;44881 B14592.145;44974 B14592.167;45028 B14592.147;44844 B14592.168;44882 B14592.149;44975 B14592.169;45029 B14592.151;44975 B14592.170;45029 B14592.153;45072 B14592.171;45096 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-360379) 67108864, degreeTerms% "12465 1;12468 -1;24303 -1;25282 -1;31656 -1;32473 -1;32556 -1;34845 -1;38401 -1;38668 -1;32572 -1;34846 -1;38403 -1;38670 -1;43780 -1;43802 -1;44056 -1;44113 -1;31688 -1;32505 -1;44842 -1;44881 -1;38425 -1;38701 -1;44974 -1;45028 -1;38427 -1;38703 -1;44975 -1;45029 -1;44070 -1;44134 -1;45072 -1;45096 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12468 B14592.192;24303 B14592.173;25282 B14592.126;31656 B14592.157;32473 B14592.127;32556 B14592.174;34845 B14592.130;38401 B14592.159;38668 B14592.131;32572 B14592.175;34846 B14592.134;38403 B14592.161;38670 B14592.135;43780 B14592.176;43802 B14592.138;44056 B14592.163;44113 B14592.139;31688 B14592.177;32505 B14592.142;44842 B14592.165;44881 B14592.143;38425 B14592.178;38701 B14592.146;44974 B14592.167;45028 B14592.147;38427 B14592.179;38703 B14592.150;44975 B14592.169;45029 B14592.151;44070 B14592.180;44134 B14592.154;45072 B14592.171;45096 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-360379) 67108864, degreeTerms% "12465 1;12468 -1;24303 -1;25282 -1;31656 -1;32473 -1;32556 -1;34845 -1;38401 -1;38668 -1;32572 -1;34846 -1;38403 -1;38670 -1;43780 -1;43802 -1;44056 -1;44113 -1;31688 -1;32505 -1;44842 -1;44881 -1;38425 -1;38701 -1;44974 -1;45028 -1;38427 -1;38703 -1;44975 -1;45029 -1;44070 -1;44134 -1;45072 -1;45096 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-686331) 67108864, degreeTerms% "12465 1;12467 -1;24317 -1;25285 -1;31658 -1;32475 -1;32572 -2;34846 -2;38403 -2;38670 -2;43780 -1;43802 -1;44056 -1;44113 -1;31690 -1;32507 -1;44844 -1;44882 -1;38427 -2;38703 -2;44975 -2;45029 -2;44070 -1;44134 -1;45072 -1;45096 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12467 B14592.123;24317 B14592.193;25285 B14592.132;31658 B14592.160;32475 B14592.133;32572 B14592.175;34846 B14592.134;38403 B14592.161;38670 B14592.135;32572 B14592.190;34846 B14592.136;38403 B14592.162;38670 B14592.137;43780 B14592.176;43802 B14592.138;44056 B14592.163;44113 B14592.139;31690 B14592.183;32507 B14592.148;44844 B14592.168;44882 B14592.149;38427 B14592.179;38703 B14592.150;44975 B14592.169;45029 B14592.151;38427 B14592.184;38703 B14592.152;44975 B14592.170;45029 B14592.153;44070 B14592.180;44134 B14592.154;45072 B14592.171;45096 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-391547) 67108864, degreeTerms% "12465 1;12466 -1;23238 -1;23605 -1;43823 -1;44800 -1;31688 -2;32505 -2;44842 -2;44881 -2;38425 -1;38701 -1;44974 -1;45028 -1;31690 -1;32507 -1;44844 -1;44882 -1;38427 -2;38703 -2;44975 -2;45029 -2;44070 -1;44134 -1;45072 -1;45096 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12466 B14592.123;23238 B14592.181;23605 B14592.140;43823 B14592.164;44800 B14592.141;31688 B14592.177;32505 B14592.142;44842 B14592.165;44881 B14592.143;31688 B14592.182;32505 B14592.144;44842 B14592.166;44881 B14592.145;38425 B14592.178;38701 B14592.146;44974 B14592.167;45028 B14592.147;31690 B14592.183;32507 B14592.148;44844 B14592.168;44882 B14592.149;38427 B14592.179;38703 B14592.150;44975 B14592.169;45029 B14592.151;38427 B14592.184;38703 B14592.152;44975 B14592.170;45029 B14592.153;44070 B14592.180;44134 B14592.154;45072 B14592.171;45096 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-981487) 33554432, degreeTerms% "12471 1;12475 -1;21739 -1;23595 -2;25270 -1;32476 -2;25286 -2;32485 -4;34834 -2;38671 -4;34848 -1;38691 -2;43803 -1;44121 -2;44795 -1;44865 -1;44874 -2;45030 -2;45040 -1;45097 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12475 B14592.123;21739 B14592.124;23595 B14592.125;25270 B14592.126;32476 B14592.127;25286 B14592.128;32485 B14592.129;34834 B14592.130;38671 B14592.131;25286 B14592.132;32485 B14592.133;34834 B14592.134;38671 B14592.135;34848 B14592.136;38691 B14592.137;43803 B14592.138;44121 B14592.139;23595 B14592.140;44795 B14592.194;32476 B14592.142;44865 B14592.185;32485 B14592.144;44874 B14592.186;38671 B14592.146;45030 B14592.147;32485 B14592.148;44874 B14592.187;38671 B14592.150;45030 B14592.151;38691 B14592.152;45040 B14592.153;44121 B14592.154;45097 B14592.155"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1074817) 67108864, degreeTerms% "12471 1;12472 -1;23232 -1;23595 -1;31674 -1;32476 -1;31680 -2;32485 -2;38404 -2;38671 -2;38415 -1;38691 -1;44057 -1;44121 -1;43828 -1;44795 -1;44823 -1;44865 -1;44831 -2;44874 -2;44976 -2;45030 -2;44986 -1;45040 -1;45073 -1;45097 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12472 B14592.191;23232 B14592.156;23595 B14592.125;31674 B14592.157;32476 B14592.127;31680 B14592.158;32485 B14592.129;38404 B14592.159;38671 B14592.131;31680 B14592.160;32485 B14592.133;38404 B14592.161;38671 B14592.135;38415 B14592.162;38691 B14592.137;44057 B14592.163;44121 B14592.139;43828 B14592.164;44795 B14592.194;44823 B14592.165;44865 B14592.185;44831 B14592.166;44874 B14592.186;44976 B14592.167;45030 B14592.147;44831 B14592.168;44874 B14592.187;44976 B14592.169;45030 B14592.151;44986 B14592.170;45040 B14592.153;45073 B14592.171;45097 B14592.155"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-767253) 67108864, degreeTerms% "12471 1;12474 -1;24293 -1;25270 -1;31674 -2;32476 -2;32559 -2;34834 -2;38404 -4;38671 -4;43782 -1;43803 -1;44057 -2;44121 -2;44823 -1;44865 -1;44976 -2;45030 -2;45073 -1;45097 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12474 B14592.123;24293 B14592.173;25270 B14592.126;31674 B14592.157;32476 B14592.127;32559 B14592.174;34834 B14592.130;38404 B14592.159;38671 B14592.131;32559 B14592.175;34834 B14592.134;38404 B14592.161;38671 B14592.135;43782 B14592.176;43803 B14592.138;44057 B14592.163;44121 B14592.139;31674 B14592.177;32476 B14592.142;44823 B14592.165;44865 B14592.185;38404 B14592.178;38671 B14592.146;44976 B14592.167;45030 B14592.147;38404 B14592.179;38671 B14592.150;44976 B14592.169;45030 B14592.151;44057 B14592.180;44121 B14592.154;45073 B14592.171;45097 B14592.155"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1258067) 67108864, degreeTerms% "12471 1;12473 -1;24318 -1;25286 -1;31680 -2;32485 -2;32559 -1;34834 -1;38404 -2;38671 -2;32584 -1;34848 -1;38415 -2;38691 -2;43782 -1;43803 -1;44057 -2;44121 -2;44831 -1;44874 -1;44976 -1;45030 -1;44986 -1;45040 -1;45073 -1;45097 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12473 B14592.188;24318 B14592.189;25286 B14592.128;31680 B14592.158;32485 B14592.129;32559 B14592.174;34834 B14592.130;38404 B14592.159;38671 B14592.131;32584 B14592.190;34848 B14592.136;38415 B14592.162;38691 B14592.137;43782 B14592.176;43803 B14592.138;44057 B14592.163;44121 B14592.139;31680 B14592.182;32485 B14592.144;44831 B14592.166;44874 B14592.186;38404 B14592.178;38671 B14592.146;44976 B14592.167;45030 B14592.147;38415 B14592.184;38691 B14592.152;44986 B14592.170;45040 B14592.153;44057 B14592.180;44121 B14592.154;45073 B14592.171;45097 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1258067) 67108864, degreeTerms% "12471 1;12473 -1;24318 -1;25286 -1;31680 -2;32485 -2;32559 -1;34834 -1;38404 -2;38671 -2;32584 -1;34848 -1;38415 -2;38691 -2;43782 -1;43803 -1;44057 -2;44121 -2;44831 -1;44874 -1;44976 -1;45030 -1;44986 -1;45040 -1;45073 -1;45097 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1074817) 67108864, degreeTerms% "12471 1;12472 -1;23232 -1;23595 -1;43828 -1;44795 -1;31674 -1;32476 -1;44823 -1;44865 -1;31680 -2;32485 -2;44831 -2;44874 -2;38404 -2;38671 -2;44976 -2;45030 -2;38415 -1;38691 -1;44986 -1;45040 -1;44057 -1;44121 -1;45073 -1;45097 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12472 B14592.191;23232 B14592.156;23595 B14592.125;31674 B14592.157;32476 B14592.127;31680 B14592.158;32485 B14592.129;38404 B14592.159;38671 B14592.131;31680 B14592.160;32485 B14592.133;38404 B14592.161;38671 B14592.135;38415 B14592.162;38691 B14592.137;44057 B14592.163;44121 B14592.139;43828 B14592.164;44795 B14592.194;44823 B14592.165;44865 B14592.185;44831 B14592.166;44874 B14592.186;44976 B14592.167;45030 B14592.147;44831 B14592.168;44874 B14592.187;44976 B14592.169;45030 B14592.151;44986 B14592.170;45040 B14592.153;45073 B14592.171;45097 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (58099) 67108864, degreeTerms% "12476 1;12480 -1;21740 -1;23596 -2;25272 -2;32477 -4;34835 -1;38672 -2;25287 -1;32486 -2;34837 -2;38674 -4;43804 -1;44122 -2;44796 -1;44866 -2;45031 -1;44876 -1;45032 -2;45098 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12480 B14592.123;21740 B14592.124;23596 B14592.125;25272 B14592.126;32477 B14592.127;25272 B14592.128;32477 B14592.129;34835 B14592.130;38672 B14592.131;25287 B14592.132;32486 B14592.133;34837 B14592.134;38674 B14592.135;34837 B14592.136;38674 B14592.137;43804 B14592.138;44122 B14592.139;23596 B14592.140;44796 B14592.194;32477 B14592.142;44866 B14592.185;32477 B14592.144;44866 B14592.186;38672 B14592.146;45031 B14592.147;32486 B14592.148;44876 B14592.187;38674 B14592.150;45032 B14592.151;38674 B14592.152;45032 B14592.153;44122 B14592.154;45098 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (341607) 67108864, degreeTerms% "12476 1;12477 -1;23233 -1;23596 -1;31675 -2;32477 -2;38405 -1;38672 -1;31681 -1;32486 -1;38406 -2;38674 -2;44058 -1;44122 -1;43829 -1;44796 -1;44824 -2;44866 -2;44977 -1;45031 -1;44833 -1;44876 -1;44978 -2;45032 -2;45074 -1;45098 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12477 B14592.191;23233 B14592.156;23596 B14592.125;31675 B14592.157;32477 B14592.127;31675 B14592.158;32477 B14592.129;38405 B14592.159;38672 B14592.131;31681 B14592.160;32486 B14592.133;38406 B14592.161;38674 B14592.135;38406 B14592.162;38674 B14592.137;44058 B14592.163;44122 B14592.139;43829 B14592.164;44796 B14592.194;44824 B14592.165;44866 B14592.185;44824 B14592.166;44866 B14592.186;44977 B14592.167;45031 B14592.147;44833 B14592.168;44876 B14592.187;44978 B14592.169;45032 B14592.151;44978 B14592.170;45032 B14592.153;45074 B14592.171;45098 B14592.155"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (38175) 8388608, degreeTerms% "12476 1;12479 -1;24297 -1;25272 -1;31675 -2;32477 -2;32562 -1;34835 -1;38405 -2;38672 -2;32566 -1;34837 -1;38406 -2;38674 -2;43783 -1;43804 -1;44058 -2;44122 -2;44824 -1;44866 -1;44977 -1;45031 -1;44978 -1;45032 -1;45074 -1;45098 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12479 B14592.192;24297 B14592.173;25272 B14592.126;31675 B14592.157;32477 B14592.127;32562 B14592.174;34835 B14592.130;38405 B14592.159;38672 B14592.131;32566 B14592.175;34837 B14592.134;38406 B14592.161;38674 B14592.135;43783 B14592.176;43804 B14592.138;44058 B14592.163;44122 B14592.139;31675 B14592.177;32477 B14592.142;44824 B14592.165;44866 B14592.185;38405 B14592.178;38672 B14592.146;44977 B14592.167;45031 B14592.147;38406 B14592.179;38674 B14592.150;44978 B14592.169;45032 B14592.151;44058 B14592.180;44122 B14592.154;45074 B14592.171;45098 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (38175) 8388608, degreeTerms% "12476 1;12479 -1;24297 -1;25272 -1;31675 -2;32477 -2;32562 -1;34835 -1;38405 -2;38672 -2;32566 -1;34837 -1;38406 -2;38674 -2;43783 -1;43804 -1;44058 -2;44122 -2;44824 -1;44866 -1;44977 -1;45031 -1;44978 -1;45032 -1;45074 -1;45098 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (44037) 4194304, degreeTerms% "12476 1;12478 -1;24319 -1;25287 -1;31681 -2;32486 -2;32566 -2;34837 -2;38406 -4;38674 -4;43783 -1;43804 -1;44058 -2;44122 -2;44833 -1;44876 -1;44978 -2;45032 -2;45074 -1;45098 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12478 B14592.123;24319 B14592.193;25287 B14592.132;31681 B14592.160;32486 B14592.133;32566 B14592.175;34837 B14592.134;38406 B14592.161;38674 B14592.135;32566 B14592.190;34837 B14592.136;38406 B14592.162;38674 B14592.137;43783 B14592.176;43804 B14592.138;44058 B14592.163;44122 B14592.139;31681 B14592.183;32486 B14592.148;44833 B14592.168;44876 B14592.187;38406 B14592.179;38674 B14592.150;44978 B14592.169;45032 B14592.151;38406 B14592.184;38674 B14592.152;44978 B14592.170;45032 B14592.153;44058 B14592.180;44122 B14592.154;45074 B14592.171;45098 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (341607) 67108864, degreeTerms% "12476 1;12477 -1;23233 -1;23596 -1;43829 -1;44796 -1;31675 -2;32477 -2;44824 -2;44866 -2;38405 -1;38672 -1;44977 -1;45031 -1;31681 -1;32486 -1;44833 -1;44876 -1;38406 -2;38674 -2;44978 -2;45032 -2;44058 -1;44122 -1;45074 -1;45098 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12477 B14592.191;23233 B14592.156;23596 B14592.125;31675 B14592.157;32477 B14592.127;31675 B14592.158;32477 B14592.129;38405 B14592.159;38672 B14592.131;31681 B14592.160;32486 B14592.133;38406 B14592.161;38674 B14592.135;38406 B14592.162;38674 B14592.137;44058 B14592.163;44122 B14592.139;43829 B14592.164;44796 B14592.194;44824 B14592.165;44866 B14592.185;44824 B14592.166;44866 B14592.186;44977 B14592.167;45031 B14592.147;44833 B14592.168;44876 B14592.187;44978 B14592.169;45032 B14592.151;44978 B14592.170;45032 B14592.153;45074 B14592.171;45098 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-278325) 16777216, degreeTerms% "12481 1;12485 -1;21742 -1;23598 -2;25276 -1;32481 -2;25292 -2;32490 -4;34841 -2;38677 -4;34853 -1;38694 -2;43805 -1;44125 -2;44800 -1;44873 -1;44882 -2;45036 -2;45043 -1;45101 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12485 B14592.123;21742 B14592.124;23598 B14592.125;25276 B14592.126;32481 B14592.127;25292 B14592.128;32490 B14592.129;34841 B14592.130;38677 B14592.131;25292 B14592.132;32490 B14592.133;34841 B14592.134;38677 B14592.135;34853 B14592.136;38694 B14592.137;43805 B14592.138;44125 B14592.139;23598 B14592.140;44800 B14592.194;32481 B14592.142;44873 B14592.185;32490 B14592.144;44882 B14592.186;38677 B14592.146;45036 B14592.147;32490 B14592.148;44882 B14592.187;38677 B14592.150;45036 B14592.151;38694 B14592.152;45043 B14592.153;44125 B14592.154;45101 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-425447) 67108864, degreeTerms% "12481 1;12482 -1;23225 -1;23598 -1;31668 -1;32481 -1;31669 -2;32490 -2;38409 -2;38677 -2;38418 -1;38694 -1;44061 -1;44125 -1;43816 -1;44800 -1;44830 -1;44873 -1;44839 -2;44882 -2;44982 -2;45036 -2;44989 -1;45043 -1;45077 -1;45101 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12482 B14592.191;23225 B14592.156;23598 B14592.125;31668 B14592.157;32481 B14592.127;31669 B14592.158;32490 B14592.129;38409 B14592.159;38677 B14592.131;31669 B14592.160;32490 B14592.133;38409 B14592.161;38677 B14592.135;38418 B14592.162;38694 B14592.137;44061 B14592.163;44125 B14592.139;43816 B14592.164;44800 B14592.194;44830 B14592.165;44873 B14592.185;44839 B14592.166;44882 B14592.186;44982 B14592.167;45036 B14592.147;44839 B14592.168;44882 B14592.187;44982 B14592.169;45036 B14592.151;44989 B14592.170;45043 B14592.153;45077 B14592.171;45101 B14592.155"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-20695) 33554432, degreeTerms% "12481 1;12484 -1;24298 -1;25276 -1;31668 -2;32481 -2;32567 -2;34841 -2;38409 -4;38677 -4;43784 -1;43805 -1;44061 -2;44125 -2;44830 -1;44873 -1;44982 -2;45036 -2;45077 -1;45101 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12484 B14592.123;24298 B14592.173;25276 B14592.126;31668 B14592.157;32481 B14592.127;32567 B14592.174;34841 B14592.130;38409 B14592.159;38677 B14592.131;32567 B14592.175;34841 B14592.134;38409 B14592.161;38677 B14592.135;43784 B14592.176;43805 B14592.138;44061 B14592.163;44125 B14592.139;31668 B14592.177;32481 B14592.142;44830 B14592.165;44873 B14592.185;38409 B14592.178;38677 B14592.146;44982 B14592.167;45036 B14592.147;38409 B14592.179;38677 B14592.150;44982 B14592.169;45036 B14592.151;44061 B14592.180;44125 B14592.154;45077 B14592.171;45101 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-100401) 67108864, degreeTerms% "12481 1;12483 -1;24320 -1;25292 -1;31669 -2;32490 -2;32567 -1;34841 -1;38409 -2;38677 -2;32585 -1;34853 -1;38418 -2;38694 -2;43784 -1;43805 -1;44061 -2;44125 -2;44839 -1;44882 -1;44982 -1;45036 -1;44989 -1;45043 -1;45077 -1;45101 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12483 B14592.188;24320 B14592.189;25292 B14592.128;31669 B14592.158;32490 B14592.129;32567 B14592.174;34841 B14592.130;38409 B14592.159;38677 B14592.131;32585 B14592.190;34853 B14592.136;38418 B14592.162;38694 B14592.137;43784 B14592.176;43805 B14592.138;44061 B14592.163;44125 B14592.139;31669 B14592.182;32490 B14592.144;44839 B14592.166;44882 B14592.186;38409 B14592.178;38677 B14592.146;44982 B14592.167;45036 B14592.147;38418 B14592.184;38694 B14592.152;44989 B14592.170;45043 B14592.153;44061 B14592.180;44125 B14592.154;45077 B14592.171;45101 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-100401) 67108864, degreeTerms% "12481 1;12483 -1;24320 -1;25292 -1;31669 -2;32490 -2;32567 -1;34841 -1;38409 -2;38677 -2;32585 -1;34853 -1;38418 -2;38694 -2;43784 -1;43805 -1;44061 -2;44125 -2;44839 -1;44882 -1;44982 -1;45036 -1;44989 -1;45043 -1;45077 -1;45101 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-425447) 67108864, degreeTerms% "12481 1;12482 -1;23225 -1;23598 -1;43816 -1;44800 -1;31668 -1;32481 -1;44830 -1;44873 -1;31669 -2;32490 -2;44839 -2;44882 -2;38409 -2;38677 -2;44982 -2;45036 -2;38418 -1;38694 -1;44989 -1;45043 -1;44061 -1;44125 -1;45077 -1;45101 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12482 B14592.191;23225 B14592.156;23598 B14592.125;31668 B14592.157;32481 B14592.127;31669 B14592.158;32490 B14592.129;38409 B14592.159;38677 B14592.131;31669 B14592.160;32490 B14592.133;38409 B14592.161;38677 B14592.135;38418 B14592.162;38694 B14592.137;44061 B14592.163;44125 B14592.139;43816 B14592.164;44800 B14592.194;44830 B14592.165;44873 B14592.185;44839 B14592.166;44882 B14592.186;44982 B14592.167;45036 B14592.147;44839 B14592.168;44882 B14592.187;44982 B14592.169;45036 B14592.151;44989 B14592.170;45043 B14592.153;45077 B14592.171;45101 B14592.155"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-427271) 67108864, degreeTerms% "12486 1;12491 -1;21743 -1;23599 -2;25274 -1;32482 -2;25289 -1;32491 -2;34838 -1;38678 -2;25293 -1;32494 -2;34839 -1;38680 -2;34851 -1;38697 -2;43806 -1;44128 -2;44798 -1;44869 -1;44877 -1;45037 -1;44880 -1;45038 -1;45045 -1;45102 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12491 B14592.123;21743 B14592.124;23599 B14592.125;25274 B14592.126;32482 B14592.127;25289 B14592.128;32491 B14592.129;34838 B14592.130;38678 B14592.131;25293 B14592.132;32494 B14592.133;34839 B14592.134;38680 B14592.135;34851 B14592.136;38697 B14592.137;43806 B14592.138;44128 B14592.139;23599 B14592.140;44798 B14592.194;32482 B14592.142;44869 B14592.185;32491 B14592.144;44877 B14592.186;38678 B14592.146;45037 B14592.147;32494 B14592.148;44880 B14592.187;38680 B14592.150;45038 B14592.151;38697 B14592.152;45045 B14592.153;44128 B14592.154;45102 B14592.155"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-739901) 67108864, degreeTerms% "12486 1;12487 -1;23235 -1;23599 -1;31677 -1;32482 -1;31683 -1;32491 -1;38410 -1;38678 -1;31686 -1;32494 -1;38412 -1;38680 -1;38421 -1;38697 -1;44064 -1;44128 -1;43830 -1;44798 -1;44826 -1;44869 -1;44834 -1;44877 -1;44983 -1;45037 -1;44837 -1;44880 -1;44984 -1;45038 -1;44991 -1;45045 -1;45078 -1;45102 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12487 B14592.191;23235 B14592.156;23599 B14592.125;31677 B14592.157;32482 B14592.127;31683 B14592.158;32491 B14592.129;38410 B14592.159;38678 B14592.131;31686 B14592.160;32494 B14592.133;38412 B14592.161;38680 B14592.135;38421 B14592.162;38697 B14592.137;44064 B14592.163;44128 B14592.139;43830 B14592.164;44798 B14592.194;44826 B14592.165;44869 B14592.185;44834 B14592.166;44877 B14592.186;44983 B14592.167;45037 B14592.147;44837 B14592.168;44880 B14592.187;44984 B14592.169;45038 B14592.151;44991 B14592.170;45045 B14592.153;45078 B14592.171;45102 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-72059) 16777216, degreeTerms% "12486 1;12490 -1;24294 -1;25274 -1;31677 -2;32482 -2;32553 -1;34838 -1;38410 -2;38678 -2;32560 -1;34839 -1;38412 -2;38680 -2;43785 -1;43806 -1;44064 -2;44128 -2;44826 -1;44869 -1;44983 -1;45037 -1;44984 -1;45038 -1;45078 -1;45102 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12490 B14592.123;24294 B14592.173;25274 B14592.126;31677 B14592.157;32482 B14592.127;32553 B14592.174;34838 B14592.130;38410 B14592.159;38678 B14592.131;32560 B14592.175;34839 B14592.134;38412 B14592.161;38680 B14592.135;43785 B14592.176;43806 B14592.138;44064 B14592.163;44128 B14592.139;31677 B14592.177;32482 B14592.142;44826 B14592.165;44869 B14592.185;38410 B14592.178;38678 B14592.146;44983 B14592.167;45037 B14592.147;38412 B14592.179;38680 B14592.150;44984 B14592.169;45038 B14592.151;44064 B14592.180;44128 B14592.154;45078 B14592.171;45102 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-122387) 67108864, degreeTerms% "12486 1;12489 -1;24304 -1;25289 -1;31683 -2;32491 -2;32553 -1;34838 -1;38410 -2;38678 -2;32573 -1;34851 -1;38421 -2;38697 -2;43785 -1;43806 -1;44064 -2;44128 -2;44834 -1;44877 -1;44983 -1;45037 -1;44991 -1;45045 -1;45078 -1;45102 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12489 B14592.123;24304 B14592.189;25289 B14592.128;31683 B14592.158;32491 B14592.129;32553 B14592.174;34838 B14592.130;38410 B14592.159;38678 B14592.131;32573 B14592.190;34851 B14592.136;38421 B14592.162;38697 B14592.137;43785 B14592.176;43806 B14592.138;44064 B14592.163;44128 B14592.139;31683 B14592.182;32491 B14592.144;44834 B14592.166;44877 B14592.186;38410 B14592.178;38678 B14592.146;44983 B14592.167;45037 B14592.147;38421 B14592.184;38697 B14592.152;44991 B14592.170;45045 B14592.153;44064 B14592.180;44128 B14592.154;45078 B14592.171;45102 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-479771) 67108864, degreeTerms% "12486 1;12488 -1;24321 -1;25293 -1;31686 -2;32494 -2;32560 -1;34839 -1;38412 -2;38680 -2;32573 -1;34851 -1;38421 -2;38697 -2;43785 -1;43806 -1;44064 -2;44128 -2;44837 -1;44880 -1;44984 -1;45038 -1;44991 -1;45045 -1;45078 -1;45102 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12488 B14592.123;24321 B14592.193;25293 B14592.132;31686 B14592.160;32494 B14592.133;32560 B14592.175;34839 B14592.134;38412 B14592.161;38680 B14592.135;32573 B14592.190;34851 B14592.136;38421 B14592.162;38697 B14592.137;43785 B14592.176;43806 B14592.138;44064 B14592.163;44128 B14592.139;31686 B14592.183;32494 B14592.148;44837 B14592.168;44880 B14592.187;38412 B14592.179;38680 B14592.150;44984 B14592.169;45038 B14592.151;38421 B14592.184;38697 B14592.152;44991 B14592.170;45045 B14592.153;44064 B14592.180;44128 B14592.154;45078 B14592.171;45102 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-739901) 67108864, degreeTerms% "12486 1;12487 -1;23235 -1;23599 -1;43830 -1;44798 -1;31677 -1;32482 -1;44826 -1;44869 -1;31683 -1;32491 -1;44834 -1;44877 -1;38410 -1;38678 -1;44983 -1;45037 -1;31686 -1;32494 -1;44837 -1;44880 -1;38412 -1;38680 -1;44984 -1;45038 -1;38421 -1;38697 -1;44991 -1;45045 -1;44064 -1;44128 -1;45078 -1;45102 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12487 B14592.191;23235 B14592.156;23599 B14592.125;31677 B14592.157;32482 B14592.127;31683 B14592.158;32491 B14592.129;38410 B14592.159;38678 B14592.131;31686 B14592.160;32494 B14592.133;38412 B14592.161;38680 B14592.135;38421 B14592.162;38697 B14592.137;44064 B14592.163;44128 B14592.139;43830 B14592.164;44798 B14592.194;44826 B14592.165;44869 B14592.185;44834 B14592.166;44877 B14592.186;44983 B14592.167;45037 B14592.147;44837 B14592.168;44880 B14592.187;44984 B14592.169;45038 B14592.151;44991 B14592.170;45045 B14592.153;45078 B14592.171;45102 B14592.155"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-107735) 16777216, degreeTerms% "12492 1;12496 -1;21744 -1;23600 -2;25277 -1;32484 -2;25290 -2;32492 -4;34840 -2;38682 -4;34850 -1;38695 -2;43807 -1;44129 -2;44799 -1;44871 -1;44879 -2;45039 -2;45044 -1;45103 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12496 B14592.123;21744 B14592.124;23600 B14592.125;25277 B14592.126;32484 B14592.127;25290 B14592.128;32492 B14592.129;34840 B14592.130;38682 B14592.131;25290 B14592.132;32492 B14592.133;34840 B14592.134;38682 B14592.135;34850 B14592.136;38695 B14592.137;43807 B14592.138;44129 B14592.139;23600 B14592.140;44799 B14592.194;32484 B14592.142;44871 B14592.185;32492 B14592.144;44879 B14592.186;38682 B14592.146;45039 B14592.147;32492 B14592.148;44879 B14592.187;38682 B14592.150;45039 B14592.151;38695 B14592.152;45044 B14592.153;44129 B14592.154;45103 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-386455) 67108864, degreeTerms% "12492 1;12493 -1;23236 -1;23600 -1;31679 -1;32484 -1;31684 -2;32492 -2;38414 -2;38682 -2;38419 -1;38695 -1;44065 -1;44129 -1;43831 -1;44799 -1;44828 -1;44871 -1;44836 -2;44879 -2;44985 -2;45039 -2;44990 -1;45044 -1;45079 -1;45103 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12493 B14592.191;23236 B14592.156;23600 B14592.125;31679 B14592.157;32484 B14592.127;31684 B14592.158;32492 B14592.129;38414 B14592.159;38682 B14592.131;31684 B14592.160;32492 B14592.133;38414 B14592.161;38682 B14592.135;38419 B14592.162;38695 B14592.137;44065 B14592.163;44129 B14592.139;43831 B14592.164;44799 B14592.194;44828 B14592.165;44871 B14592.185;44836 B14592.166;44879 B14592.186;44985 B14592.167;45039 B14592.147;44836 B14592.168;44879 B14592.187;44985 B14592.169;45039 B14592.151;44990 B14592.170;45044 B14592.153;45079 B14592.171;45103 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-325135) 33554432, degreeTerms% "12492 1;12495 -1;24299 -1;25277 -1;31679 -2;32484 -2;32563 -2;34840 -2;38414 -4;38682 -4;43787 -1;43807 -1;44065 -2;44129 -2;44828 -1;44871 -1;44985 -2;45039 -2;45079 -1;45103 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12495 B14592.123;24299 B14592.173;25277 B14592.126;31679 B14592.157;32484 B14592.127;32563 B14592.174;34840 B14592.130;38414 B14592.159;38682 B14592.131;32563 B14592.175;34840 B14592.134;38414 B14592.161;38682 B14592.135;43787 B14592.176;43807 B14592.138;44065 B14592.163;44129 B14592.139;31679 B14592.177;32484 B14592.142;44828 B14592.165;44871 B14592.185;38414 B14592.178;38682 B14592.146;44985 B14592.167;45039 B14592.147;38414 B14592.179;38682 B14592.150;44985 B14592.169;45039 B14592.151;44065 B14592.180;44129 B14592.154;45079 B14592.171;45103 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9307) 16777216, degreeTerms% "12492 1;12494 -1;24305 -1;25290 -1;31684 -2;32492 -2;32563 -1;34840 -1;38414 -2;38682 -2;32557 -1;34850 -1;38419 -2;38695 -2;43787 -1;43807 -1;44065 -2;44129 -2;44836 -1;44879 -1;44985 -1;45039 -1;44990 -1;45044 -1;45079 -1;45103 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12494 B14592.188;24305 B14592.195;25290 B14592.128;31684 B14592.158;32492 B14592.129;32563 B14592.174;34840 B14592.130;38414 B14592.159;38682 B14592.131;32557 B14592.190;34850 B14592.136;38419 B14592.162;38695 B14592.137;43787 B14592.176;43807 B14592.138;44065 B14592.163;44129 B14592.139;31684 B14592.182;32492 B14592.144;44836 B14592.166;44879 B14592.186;38414 B14592.178;38682 B14592.146;44985 B14592.167;45039 B14592.147;38419 B14592.184;38695 B14592.152;44990 B14592.170;45044 B14592.153;44065 B14592.180;44129 B14592.154;45079 B14592.171;45103 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9307) 16777216, degreeTerms% "12492 1;12494 -1;24305 -1;25290 -1;31684 -2;32492 -2;32563 -1;34840 -1;38414 -2;38682 -2;32557 -1;34850 -1;38419 -2;38695 -2;43787 -1;43807 -1;44065 -2;44129 -2;44836 -1;44879 -1;44985 -1;45039 -1;44990 -1;45044 -1;45079 -1;45103 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12494 B14592.188;24305 B14592.195;25290 B14592.128;31684 B14592.158;32492 B14592.129;32563 B14592.174;34840 B14592.130;38414 B14592.159;38682 B14592.131;32557 B14592.190;34850 B14592.136;38419 B14592.162;38695 B14592.137;43787 B14592.176;43807 B14592.138;44065 B14592.163;44129 B14592.139;31684 B14592.182;32492 B14592.144;44836 B14592.166;44879 B14592.186;38414 B14592.178;38682 B14592.146;44985 B14592.167;45039 B14592.147;38419 B14592.184;38695 B14592.152;44990 B14592.170;45044 B14592.153;44065 B14592.180;44129 B14592.154;45079 B14592.171;45103 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-386455) 67108864, degreeTerms% "12492 1;12493 -1;23236 -1;23600 -1;43831 -1;44799 -1;31679 -1;32484 -1;44828 -1;44871 -1;31684 -2;32492 -2;44836 -2;44879 -2;38414 -2;38682 -2;44985 -2;45039 -2;38419 -1;38695 -1;44990 -1;45044 -1;44065 -1;44129 -1;45079 -1;45103 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12493 B14592.191;23236 B14592.156;23600 B14592.125;31679 B14592.157;32484 B14592.127;31684 B14592.158;32492 B14592.129;38414 B14592.159;38682 B14592.131;31684 B14592.160;32492 B14592.133;38414 B14592.161;38682 B14592.135;38419 B14592.162;38695 B14592.137;44065 B14592.163;44129 B14592.139;43831 B14592.164;44799 B14592.194;44828 B14592.165;44871 B14592.185;44836 B14592.166;44879 B14592.186;44985 B14592.167;45039 B14592.147;44836 B14592.168;44879 B14592.187;44985 B14592.169;45039 B14592.151;44990 B14592.170;45044 B14592.153;45079 B14592.171;45103 B14592.155"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-375895) 67108864, degreeTerms% "12497 1;12500 -1;21748 -1;23606 -2;25307 -3;32513 -6;34862 -3;38709 -6;43808 -1;44139 -2;44801 -1;44891 -3;45058 -3;45104 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12500 B14592.123;21748 B14592.124;23606 B14592.125;25307 B14592.126;32513 B14592.127;25307 B14592.128;32513 B14592.129;34862 B14592.130;38709 B14592.131;25307 B14592.132;32513 B14592.133;34862 B14592.134;38709 B14592.135;34862 B14592.136;38709 B14592.137;43808 B14592.138;44139 B14592.139;23606 B14592.140;44801 B14592.141;32513 B14592.142;44891 B14592.143;32513 B14592.144;44891 B14592.145;38709 B14592.146;45058 B14592.147;32513 B14592.148;44891 B14592.149;38709 B14592.150;45058 B14592.151;38709 B14592.152;45058 B14592.153;44139 B14592.154;45104 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-82383) 33554432, degreeTerms% "12497 1;12498 -1;23223 -1;23606 -1;31667 -3;32513 -3;38433 -3;38709 -3;44075 -1;44139 -1;43813 -1;44801 -1;44864 -3;44891 -3;45004 -3;45058 -3;45080 -1;45104 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12498 B14592.191;23223 B14592.156;23606 B14592.125;31667 B14592.157;32513 B14592.127;31667 B14592.158;32513 B14592.129;38433 B14592.159;38709 B14592.131;31667 B14592.160;32513 B14592.133;38433 B14592.161;38709 B14592.135;38433 B14592.162;38709 B14592.137;44075 B14592.163;44139 B14592.139;43813 B14592.164;44801 B14592.141;44864 B14592.165;44891 B14592.143;44864 B14592.166;44891 B14592.145;45004 B14592.167;45058 B14592.147;44864 B14592.168;44891 B14592.149;45004 B14592.169;45058 B14592.151;45004 B14592.170;45058 B14592.153;45080 B14592.171;45104 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "12497 1;12499 -1;24322 -1;25307 -1;31667 -2;32513 -2;32586 -2;34862 -2;38433 -4;38709 -4;43789 -1;43808 -1;44075 -2;44139 -2;44864 -1;44891 -1;45004 -2;45058 -2;45080 -1;45104 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12499 B14592.172;24322 B14592.173;25307 B14592.126;31667 B14592.157;32513 B14592.127;32586 B14592.174;34862 B14592.130;38433 B14592.159;38709 B14592.131;32586 B14592.175;34862 B14592.134;38433 B14592.161;38709 B14592.135;43789 B14592.176;43808 B14592.138;44075 B14592.163;44139 B14592.139;31667 B14592.177;32513 B14592.142;44864 B14592.165;44891 B14592.143;38433 B14592.178;38709 B14592.146;45004 B14592.167;45058 B14592.147;38433 B14592.179;38709 B14592.150;45004 B14592.169;45058 B14592.151;44075 B14592.180;44139 B14592.154;45080 B14592.171;45104 B14592.155"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "12497 1;12499 -1;24322 -1;25307 -1;31667 -2;32513 -2;32586 -2;34862 -2;38433 -4;38709 -4;43789 -1;43808 -1;44075 -2;44139 -2;44864 -1;44891 -1;45004 -2;45058 -2;45080 -1;45104 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "12497 1;12499 -1;24322 -1;25307 -1;31667 -2;32513 -2;32586 -2;34862 -2;38433 -4;38709 -4;43789 -1;43808 -1;44075 -2;44139 -2;44864 -1;44891 -1;45004 -2;45058 -2;45080 -1;45104 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-82383) 33554432, degreeTerms% "12497 1;12498 -1;23223 -1;23606 -1;43813 -1;44801 -1;31667 -3;32513 -3;44864 -3;44891 -3;38433 -3;38709 -3;45004 -3;45058 -3;44075 -1;44139 -1;45080 -1;45104 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12498 B14592.191;23223 B14592.156;23606 B14592.125;31667 B14592.157;32513 B14592.127;31667 B14592.158;32513 B14592.129;38433 B14592.159;38709 B14592.131;31667 B14592.160;32513 B14592.133;38433 B14592.161;38709 B14592.135;38433 B14592.162;38709 B14592.137;44075 B14592.163;44139 B14592.139;43813 B14592.164;44801 B14592.141;44864 B14592.165;44891 B14592.143;44864 B14592.166;44891 B14592.145;45004 B14592.167;45058 B14592.147;44864 B14592.168;44891 B14592.149;45004 B14592.169;45058 B14592.151;45004 B14592.170;45058 B14592.153;45080 B14592.171;45104 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-238425) 67108864, degreeTerms% "12501 1;12505 -1;21749 -1;23608 -2;25302 -2;32514 -4;34856 -1;38710 -2;25308 -1;32516 -2;34861 -2;38712 -4;43809 -1;44141 -2;44803 -1;44888 -2;45059 -1;44892 -1;45060 -2;45105 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12505 B14592.123;21749 B14592.124;23608 B14592.125;25302 B14592.126;32514 B14592.127;25302 B14592.128;32514 B14592.129;34856 B14592.130;38710 B14592.131;25308 B14592.132;32516 B14592.133;34861 B14592.134;38712 B14592.135;34861 B14592.136;38712 B14592.137;43809 B14592.138;44141 B14592.139;23608 B14592.140;44803 B14592.141;32514 B14592.142;44888 B14592.185;32514 B14592.144;44888 B14592.186;38710 B14592.146;45059 B14592.147;32516 B14592.148;44892 B14592.187;38712 B14592.150;45060 B14592.151;38712 B14592.152;45060 B14592.153;44141 B14592.154;45105 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-840345) 67108864, degreeTerms% "12501 1;12502 -1;23227 -1;23608 -1;31671 -2;32514 -2;38434 -1;38710 -1;31673 -1;32516 -1;38436 -2;38712 -2;44077 -1;44141 -1;43817 -1;44803 -1;44853 -2;44888 -2;45005 -1;45059 -1;44860 -1;44892 -1;45006 -2;45060 -2;45081 -1;45105 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12502 B14592.191;23227 B14592.156;23608 B14592.125;31671 B14592.157;32514 B14592.127;31671 B14592.158;32514 B14592.129;38434 B14592.159;38710 B14592.131;31673 B14592.160;32516 B14592.133;38436 B14592.161;38712 B14592.135;38436 B14592.162;38712 B14592.137;44077 B14592.163;44141 B14592.139;43817 B14592.164;44803 B14592.141;44853 B14592.165;44888 B14592.185;44853 B14592.166;44888 B14592.186;45005 B14592.167;45059 B14592.147;44860 B14592.168;44892 B14592.187;45006 B14592.169;45060 B14592.151;45006 B14592.170;45060 B14592.153;45081 B14592.171;45105 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-114319) 8388608, degreeTerms% "12501 1;12504 -1;24306 -1;25302 -1;31671 -2;32514 -2;32558 -1;34856 -1;38434 -2;38710 -2;32574 -1;34861 -1;38436 -2;38712 -2;43790 -1;43809 -1;44077 -2;44141 -2;44853 -1;44888 -1;45005 -1;45059 -1;45006 -1;45060 -1;45081 -1;45105 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12504 B14592.192;24306 B14592.173;25302 B14592.126;31671 B14592.157;32514 B14592.127;32558 B14592.174;34856 B14592.130;38434 B14592.159;38710 B14592.131;32574 B14592.175;34861 B14592.134;38436 B14592.161;38712 B14592.135;43790 B14592.176;43809 B14592.138;44077 B14592.163;44141 B14592.139;31671 B14592.177;32514 B14592.142;44853 B14592.165;44888 B14592.185;38434 B14592.178;38710 B14592.146;45005 B14592.167;45059 B14592.147;38436 B14592.179;38712 B14592.150;45006 B14592.169;45060 B14592.151;44077 B14592.180;44141 B14592.154;45081 B14592.171;45105 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-114319) 8388608, degreeTerms% "12501 1;12504 -1;24306 -1;25302 -1;31671 -2;32514 -2;32558 -1;34856 -1;38434 -2;38710 -2;32574 -1;34861 -1;38436 -2;38712 -2;43790 -1;43809 -1;44077 -2;44141 -2;44853 -1;44888 -1;45005 -1;45059 -1;45006 -1;45060 -1;45081 -1;45105 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-23381) 16777216, degreeTerms% "12501 1;12503 -1;24323 -1;25308 -1;31673 -2;32516 -2;32574 -2;34861 -2;38436 -4;38712 -4;43790 -1;43809 -1;44077 -2;44141 -2;44860 -1;44892 -1;45006 -2;45060 -2;45081 -1;45105 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12503 B14592.123;24323 B14592.193;25308 B14592.132;31673 B14592.160;32516 B14592.133;32574 B14592.175;34861 B14592.134;38436 B14592.161;38712 B14592.135;32574 B14592.190;34861 B14592.136;38436 B14592.162;38712 B14592.137;43790 B14592.176;43809 B14592.138;44077 B14592.163;44141 B14592.139;31673 B14592.183;32516 B14592.148;44860 B14592.168;44892 B14592.187;38436 B14592.179;38712 B14592.150;45006 B14592.169;45060 B14592.151;38436 B14592.184;38712 B14592.152;45006 B14592.170;45060 B14592.153;44077 B14592.180;44141 B14592.154;45081 B14592.171;45105 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-840345) 67108864, degreeTerms% "12501 1;12502 -1;23227 -1;23608 -1;43817 -1;44803 -1;31671 -2;32514 -2;44853 -2;44888 -2;38434 -1;38710 -1;45005 -1;45059 -1;31673 -1;32516 -1;44860 -1;44892 -1;38436 -2;38712 -2;45006 -2;45060 -2;44077 -1;44141 -1;45081 -1;45105 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12502 B14592.191;23227 B14592.156;23608 B14592.125;31671 B14592.157;32514 B14592.127;31671 B14592.158;32514 B14592.129;38434 B14592.159;38710 B14592.131;31673 B14592.160;32516 B14592.133;38436 B14592.161;38712 B14592.135;38436 B14592.162;38712 B14592.137;44077 B14592.163;44141 B14592.139;43817 B14592.164;44803 B14592.141;44853 B14592.165;44888 B14592.185;44853 B14592.166;44888 B14592.186;45005 B14592.167;45059 B14592.147;44860 B14592.168;44892 B14592.187;45006 B14592.169;45060 B14592.151;45006 B14592.170;45060 B14592.153;45081 B14592.171;45105 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-972579) 33554432, degreeTerms% "12506 1;12510 -1;21750 -1;23609 -2;25299 -2;32517 -4;34854 -1;38713 -2;25309 -1;32523 -2;34857 -2;38720 -4;43810 -1;44146 -2;44801 -1;44883 -2;45061 -1;44891 -1;45063 -2;45106 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12510 B14592.123;21750 B14592.124;23609 B14592.125;25299 B14592.126;32517 B14592.127;25299 B14592.128;32517 B14592.129;34854 B14592.130;38713 B14592.131;25309 B14592.132;32523 B14592.133;34857 B14592.134;38720 B14592.135;34857 B14592.136;38720 B14592.137;43810 B14592.138;44146 B14592.139;23609 B14592.140;44801 B14592.194;32517 B14592.142;44883 B14592.185;32517 B14592.144;44883 B14592.186;38713 B14592.146;45061 B14592.147;32523 B14592.148;44891 B14592.187;38720 B14592.150;45063 B14592.151;38720 B14592.152;45063 B14592.153;44146 B14592.154;45106 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-123317) 16777216, degreeTerms% "12506 1;12507 -1;23239 -1;23609 -1;31691 -2;32517 -2;38437 -1;38713 -1;31697 -1;32523 -1;38444 -2;38720 -2;44082 -1;44146 -1;43832 -1;44801 -1;44848 -2;44883 -2;45007 -1;45061 -1;44858 -1;44891 -1;45009 -2;45063 -2;45082 -1;45106 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12507 B14592.191;23239 B14592.156;23609 B14592.125;31691 B14592.157;32517 B14592.127;31691 B14592.158;32517 B14592.129;38437 B14592.159;38713 B14592.131;31697 B14592.160;32523 B14592.133;38444 B14592.161;38720 B14592.135;38444 B14592.162;38720 B14592.137;44082 B14592.163;44146 B14592.139;43832 B14592.164;44801 B14592.194;44848 B14592.165;44883 B14592.185;44848 B14592.166;44883 B14592.186;45007 B14592.167;45061 B14592.147;44858 B14592.168;44891 B14592.187;45009 B14592.169;45063 B14592.151;45009 B14592.170;45063 B14592.153;45082 B14592.171;45106 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14768
end
