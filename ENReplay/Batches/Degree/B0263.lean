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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16704
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P063
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100
public import ENReplay.Keys.P044
public import ENReplay.Keys.P055
public import ENReplay.Keys.P061

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-155919) 67108864, degreeTerms% "14593 1;14595 -1;30974 -1;33084 -2;35639 -1;39837 -2;41459 -4;41905 -2;44177 -1;45058 -2;45104 -1;45767 -2;46033 -4;46192 -2;45773 -1;46039 -2;46198 -1;47268 -1;47292 -2;47307 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14595 B16704.159;30974 B16704.160;33084 B16704.105;33084 B16704.152;35639 B16704.106;39837 B16704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;44177 B16704.161;45058 B16704.113;45058 B16704.154;45104 B16704.114;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B16704.116;39837 B16704.170;41459 B16704.166;41459 B16704.171;41905 B16704.167;45773 B16704.144;46039 B16704.123;46039 B16704.145;46198 B16704.124;45767 B16704.163;46033 B16704.129;46033 B16704.158;46192 B16704.130;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-939933) 67108864, degreeTerms% "14593 1;14594 -1;30949 -1;33069 -2;35636 -1;44148 -1;45061 -2;45106 -1;39837 -2;41459 -4;41905 -2;45773 -2;46039 -4;46198 -2;45767 -1;46033 -2;46192 -1;47268 -1;47292 -2;47307 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14594 B16704.133;30949 B16704.134;33069 B16704.103;33069 B16704.135;35636 B16704.104;39837 B16704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;39837 B16704.138;41459 B16704.111;41459 B16704.139;41905 B16704.112;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B16704.116;44148 B16704.142;45061 B16704.119;45061 B16704.143;45106 B16704.120;45773 B16704.144;46039 B16704.123;46039 B16704.145;46198 B16704.124;45773 B16704.146;46039 B16704.127;46039 B16704.147;46198 B16704.128;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-830973) 67108864, degreeTerms% "14597 1;14599 -1;24454 -1;25619 -1;33073 -4;35638 -4;41460 -4;41906 -4;45059 -2;45105 -2;46035 -4;46194 -4;47293 -1;47308 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14599 B16704.100;24454 B16704.101;25619 B16704.102;33073 B16704.103;35638 B16704.104;33073 B16704.105;35638 B16704.106;41460 B16704.107;41906 B16704.108;33073 B16704.109;35638 B16704.110;41460 B16704.111;41906 B16704.112;45059 B16704.113;45105 B16704.114;46035 B16704.115;46194 B16704.116;33073 B16704.117;35638 B16704.118;45059 B16704.119;45105 B16704.120;41460 B16704.121;41906 B16704.122;46035 B16704.123;46194 B16704.124;41460 B16704.125;41906 B16704.126;46035 B16704.127;46194 B16704.128;46035 B16704.129;46194 B16704.130;47293 B16704.131;47308 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-830973) 67108864, degreeTerms% "14597 1;14599 -1;24454 -1;25619 -1;33073 -4;35638 -4;41460 -4;41906 -4;45059 -2;45105 -2;46035 -4;46194 -4;47293 -1;47308 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -1;30954 -1;33073 -2;35638 -1;39839 -2;41460 -4;41906 -2;45769 -3;46035 -6;46194 -3;44153 -1;45059 -2;45105 -1;47269 -1;47293 -2;47308 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14598 B16704.133;30954 B16704.134;33073 B16704.103;33073 B16704.135;35638 B16704.104;39839 B16704.136;41460 B16704.107;41460 B16704.137;41906 B16704.108;39839 B16704.138;41460 B16704.111;41460 B16704.139;41906 B16704.112;45769 B16704.140;46035 B16704.115;46035 B16704.141;46194 B16704.116;44153 B16704.142;45059 B16704.119;45059 B16704.143;45105 B16704.120;45769 B16704.144;46035 B16704.123;46035 B16704.145;46194 B16704.124;45769 B16704.146;46035 B16704.127;46035 B16704.147;46194 B16704.128;47269 B16704.148;47293 B16704.131;47293 B16704.149;47308 B16704.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -1;30954 -1;33073 -2;35638 -1;39839 -2;41460 -4;41906 -2;44153 -1;45059 -2;45105 -1;45769 -3;46035 -6;46194 -3;47269 -1;47293 -2;47308 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14598 B16704.133;30954 B16704.134;33073 B16704.103;33073 B16704.135;35638 B16704.104;39839 B16704.136;41460 B16704.107;41460 B16704.137;41906 B16704.108;39839 B16704.138;41460 B16704.111;41460 B16704.139;41906 B16704.112;45769 B16704.140;46035 B16704.115;46035 B16704.141;46194 B16704.116;44153 B16704.142;45059 B16704.119;45059 B16704.143;45105 B16704.120;45769 B16704.144;46035 B16704.123;46035 B16704.145;46194 B16704.124;45769 B16704.146;46035 B16704.127;46035 B16704.147;46194 B16704.128;47269 B16704.148;47293 B16704.131;47293 B16704.149;47308 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -1;30954 -1;33073 -2;35638 -1;39839 -2;41460 -4;41906 -2;44153 -1;45059 -2;45105 -1;45769 -3;46035 -6;46194 -3;47269 -1;47293 -2;47308 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -1;30954 -1;33073 -2;35638 -1;44153 -1;45059 -2;45105 -1;39839 -2;41460 -4;41906 -2;45769 -3;46035 -6;46194 -3;47269 -1;47293 -2;47308 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14598 B16704.133;30954 B16704.134;33073 B16704.103;33073 B16704.135;35638 B16704.104;39839 B16704.136;41460 B16704.107;41460 B16704.137;41906 B16704.108;39839 B16704.138;41460 B16704.111;41460 B16704.139;41906 B16704.112;45769 B16704.140;46035 B16704.115;46035 B16704.141;46194 B16704.116;44153 B16704.142;45059 B16704.119;45059 B16704.143;45105 B16704.120;45769 B16704.144;46035 B16704.123;46035 B16704.145;46194 B16704.124;45769 B16704.146;46035 B16704.127;46035 B16704.147;46194 B16704.128;47269 B16704.148;47293 B16704.131;47293 B16704.149;47308 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-513997) 33554432, degreeTerms% "14600 1;14604 -1;25726 -1;29858 -1;29866 -2;36216 -2;41083 -1;42274 -1;29877 -2;41070 -2;36226 -2;42283 -2;41090 -2;45686 -2;45697 -2;46508 -2;36234 -1;45706 -1;42303 -2;46531 -2;46543 -1;47324 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14604 B16704.199;25726 B16704.200;29858 B16704.201;29866 B16704.202;36216 B16704.203;29866 B16704.204;36216 B16704.205;41083 B16704.206;42274 B16704.207;29877 B16704.208;41070 B16704.209;36226 B16704.210;42283 B16704.211;41090 B16704.212;45686 B16704.213;45697 B16704.214;46508 B16704.215;29877 B16704.216;41070 B16704.217;41090 B16704.218;45686 B16704.219;36226 B16704.220;42283 B16704.221;45697 B16704.222;46508 B16704.223;36234 B16704.224;45706 B16704.225;42303 B16704.226;46531 B16704.227;42303 B16704.228;46531 B16704.229;46543 B16704.230;47324 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-580155) 67108864, degreeTerms% "14600 1;14603 -1;27014 -1;29858 -1;33932 -2;36216 -2;41924 -1;42274 -1;38839 -2;41070 -2;41950 -2;42283 -2;45309 -2;45686 -2;46394 -2;46508 -2;45336 -1;45706 -1;46408 -2;46531 -2;47309 -1;47324 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14603 B16704.199;27014 B16704.232;29858 B16704.201;33932 B16704.233;36216 B16704.203;33932 B16704.234;36216 B16704.205;41924 B16704.235;42274 B16704.207;38839 B16704.236;41070 B16704.209;41950 B16704.237;42283 B16704.211;45309 B16704.238;45686 B16704.213;46394 B16704.239;46508 B16704.215;38839 B16704.240;41070 B16704.217;45309 B16704.241;45686 B16704.219;41950 B16704.242;42283 B16704.221;46394 B16704.243;46508 B16704.223;45336 B16704.244;45706 B16704.225;46408 B16704.245;46531 B16704.227;46408 B16704.246;46531 B16704.229;47309 B16704.247;47324 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-374617) 33554432, degreeTerms% "14600 1;14602 -1;27036 -1;29866 -1;33932 -1;36216 -1;38866 -1;41083 -1;41924 -1;42274 -1;33968 -1;36226 -1;41950 -1;42283 -1;45343 -2;45697 -2;46394 -2;46508 -2;38869 -1;41090 -1;45309 -1;45686 -1;41959 -1;42303 -1;46408 -1;46531 -1;46420 -1;46543 -1;47309 -1;47324 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14602 B16704.248;27036 B16704.249;29866 B16704.202;33932 B16704.233;36216 B16704.203;38866 B16704.250;41083 B16704.206;41924 B16704.235;42274 B16704.207;33968 B16704.251;36226 B16704.210;41950 B16704.237;42283 B16704.211;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B16704.215;38869 B16704.253;41090 B16704.218;45309 B16704.241;45686 B16704.219;45343 B16704.254;45697 B16704.222;46394 B16704.243;46508 B16704.223;41959 B16704.255;42303 B16704.226;46408 B16704.245;46531 B16704.227;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-374617) 33554432, degreeTerms% "14600 1;14602 -1;27036 -1;29866 -1;33932 -1;36216 -1;38866 -1;41083 -1;41924 -1;42274 -1;38869 -1;41090 -1;45309 -1;45686 -1;45343 -2;45697 -2;46394 -2;46508 -2;33968 -1;36226 -1;41950 -1;42283 -1;41959 -1;42303 -1;46408 -1;46531 -1;46420 -1;46543 -1;47309 -1;47324 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14602 B16704.248;27036 B16704.249;29866 B16704.202;33932 B16704.233;36216 B16704.203;38866 B16704.250;41083 B16704.206;41924 B16704.235;42274 B16704.207;33968 B16704.251;36226 B16704.210;41950 B16704.237;42283 B16704.211;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B16704.215;38869 B16704.253;41090 B16704.218;45309 B16704.241;45686 B16704.219;45343 B16704.254;45697 B16704.222;46394 B16704.243;46508 B16704.223;41959 B16704.255;42303 B16704.226;46408 B16704.245;46531 B16704.227;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-321869) 33554432, degreeTerms% "14600 1;14601 -1;27043 -1;29877 -1;38839 -1;41070 -1;33968 -1;36226 -1;41950 -1;42283 -1;38869 -1;41090 -1;45309 -1;45686 -1;45343 -1;45697 -1;46394 -1;46508 -1;33972 -1;36234 -1;45336 -1;45706 -1;41959 -2;42303 -2;46408 -2;46531 -2;46420 -1;46543 -1;47309 -1;47324 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14601 B16704.248;27043 B16704.257;29877 B16704.208;38839 B16704.236;41070 B16704.209;33968 B16704.251;36226 B16704.210;41950 B16704.237;42283 B16704.211;38869 B16704.258;41090 B16704.212;45309 B16704.238;45686 B16704.213;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B16704.215;33972 B16704.259;36234 B16704.224;45336 B16704.244;45706 B16704.225;41959 B16704.255;42303 B16704.226;46408 B16704.245;46531 B16704.227;41959 B16704.260;42303 B16704.228;46408 B16704.246;46531 B16704.229;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-321869) 33554432, degreeTerms% "14600 1;14601 -1;27043 -1;29877 -1;38839 -1;41070 -1;38869 -1;41090 -1;45309 -1;45686 -1;33968 -1;36226 -1;41950 -1;42283 -1;45343 -1;45697 -1;46394 -1;46508 -1;33972 -1;36234 -1;45336 -1;45706 -1;41959 -2;42303 -2;46408 -2;46531 -2;46420 -1;46543 -1;47309 -1;47324 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14601 B16704.248;27043 B16704.257;29877 B16704.208;38839 B16704.236;41070 B16704.209;33968 B16704.251;36226 B16704.210;41950 B16704.237;42283 B16704.211;38869 B16704.258;41090 B16704.212;45309 B16704.238;45686 B16704.213;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B16704.215;33972 B16704.259;36234 B16704.224;45336 B16704.244;45706 B16704.225;41959 B16704.255;42303 B16704.226;46408 B16704.245;46531 B16704.227;41959 B16704.260;42303 B16704.228;46408 B16704.246;46531 B16704.229;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-318347) 33554432, degreeTerms% "14605 1;14609 -1;25727 -1;29859 -2;36217 -1;29868 -2;36218 -2;41072 -2;42275 -2;41091 -1;45687 -2;46509 -1;29878 -1;41073 -2;45688 -1;36228 -2;42286 -2;45698 -2;46511 -2;42304 -1;46533 -2;47325 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14609 B16704.199;25727 B16704.200;29859 B16704.201;29859 B16704.202;36217 B16704.203;29868 B16704.204;36218 B16704.205;41072 B16704.206;42275 B16704.207;29868 B16704.208;41072 B16704.209;36218 B16704.210;42275 B16704.211;41091 B16704.212;45687 B16704.213;45687 B16704.214;46509 B16704.215;29878 B16704.216;41073 B16704.217;41073 B16704.218;45688 B16704.219;36228 B16704.220;42286 B16704.221;45698 B16704.222;46511 B16704.223;36228 B16704.224;45698 B16704.225;42286 B16704.226;46511 B16704.227;42304 B16704.228;46533 B16704.229;46533 B16704.230;47325 B16704.231"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (72565) 67108864, degreeTerms% "14605 1;14608 -1;27017 -1;29859 -1;33936 -1;36217 -1;33940 -1;36218 -1;41927 -2;42275 -2;38845 -1;41072 -1;45317 -1;45687 -1;46395 -1;46509 -1;38846 -1;41073 -1;45312 -1;45688 -1;41952 -1;42286 -1;46396 -2;46511 -2;45338 -1;45698 -1;46410 -1;46533 -1;47310 -1;47325 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14608 B16704.261;27017 B16704.232;29859 B16704.201;33936 B16704.233;36217 B16704.203;33940 B16704.234;36218 B16704.205;41927 B16704.235;42275 B16704.207;38845 B16704.236;41072 B16704.209;41927 B16704.237;42275 B16704.211;45317 B16704.238;45687 B16704.213;46395 B16704.239;46509 B16704.215;38846 B16704.240;41073 B16704.217;45312 B16704.241;45688 B16704.219;41952 B16704.242;42286 B16704.221;46396 B16704.243;46511 B16704.223;45338 B16704.244;45698 B16704.225;46396 B16704.245;46511 B16704.227;46410 B16704.246;46533 B16704.229;47310 B16704.247;47325 B16704.231"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (72565) 67108864, degreeTerms% "14605 1;14608 -1;27017 -1;29859 -1;33936 -1;36217 -1;38845 -1;41072 -1;41927 -2;42275 -2;33940 -1;36218 -1;45317 -1;45687 -1;46395 -1;46509 -1;38846 -1;41073 -1;45312 -1;45688 -1;45338 -1;45698 -1;46396 -2;46511 -2;41952 -1;42286 -1;46410 -1;46533 -1;47310 -1;47325 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14608 B16704.261;27017 B16704.232;29859 B16704.201;33936 B16704.233;36217 B16704.203;33940 B16704.234;36218 B16704.205;41927 B16704.235;42275 B16704.207;38845 B16704.236;41072 B16704.209;41927 B16704.237;42275 B16704.211;45317 B16704.238;45687 B16704.213;46395 B16704.239;46509 B16704.215;38846 B16704.240;41073 B16704.217;45312 B16704.241;45688 B16704.219;41952 B16704.242;42286 B16704.221;46396 B16704.243;46511 B16704.223;45338 B16704.244;45698 B16704.225;46396 B16704.245;46511 B16704.227;46410 B16704.246;46533 B16704.229;47310 B16704.247;47325 B16704.231"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-69433) 67108864, degreeTerms% "14605 1;14607 -1;27038 -1;29868 -1;33940 -1;36218 -1;38845 -1;41072 -1;41927 -1;42275 -1;38870 -1;41091 -1;45317 -2;45687 -2;46395 -1;46509 -1;33970 -1;36228 -1;41952 -1;42286 -1;45338 -1;45698 -1;46396 -1;46511 -1;41960 -1;42304 -1;46410 -2;46533 -2;47310 -1;47325 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14607 B16704.261;27038 B16704.262;29868 B16704.204;33940 B16704.234;36218 B16704.205;38845 B16704.250;41072 B16704.206;41927 B16704.235;42275 B16704.207;38870 B16704.258;41091 B16704.212;45317 B16704.238;45687 B16704.213;45317 B16704.252;45687 B16704.214;46395 B16704.239;46509 B16704.215;33970 B16704.263;36228 B16704.220;41952 B16704.242;42286 B16704.221;45338 B16704.254;45698 B16704.222;46396 B16704.243;46511 B16704.223;41960 B16704.260;42304 B16704.228;46410 B16704.246;46533 B16704.229;46410 B16704.256;46533 B16704.230;47310 B16704.247;47325 B16704.231"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-69433) 67108864, degreeTerms% "14605 1;14607 -1;27038 -1;29868 -1;38845 -1;41072 -1;33940 -1;36218 -1;41927 -1;42275 -1;38870 -1;41091 -1;45317 -2;45687 -2;46395 -1;46509 -1;33970 -1;36228 -1;45338 -1;45698 -1;41952 -1;42286 -1;46396 -1;46511 -1;41960 -1;42304 -1;46410 -2;46533 -2;47310 -1;47325 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14607 B16704.261;27038 B16704.262;29868 B16704.204;33940 B16704.234;36218 B16704.205;38845 B16704.250;41072 B16704.206;41927 B16704.235;42275 B16704.207;38870 B16704.258;41091 B16704.212;45317 B16704.238;45687 B16704.213;45317 B16704.252;45687 B16704.214;46395 B16704.239;46509 B16704.215;33970 B16704.263;36228 B16704.220;41952 B16704.242;42286 B16704.221;45338 B16704.254;45698 B16704.222;46396 B16704.243;46511 B16704.223;41960 B16704.260;42304 B16704.228;46410 B16704.246;46533 B16704.229;46410 B16704.256;46533 B16704.230;47310 B16704.247;47325 B16704.231"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-375225) 67108864, degreeTerms% "14605 1;14606 -1;27044 -1;29878 -1;38846 -2;41073 -2;45312 -1;45688 -1;33970 -2;36228 -2;41952 -2;42286 -2;45338 -2;45698 -2;46396 -2;46511 -2;41960 -1;42304 -1;46410 -2;46533 -2;47310 -1;47325 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14606 B16704.199;27044 B16704.264;29878 B16704.216;38846 B16704.240;41073 B16704.217;38846 B16704.253;41073 B16704.218;45312 B16704.241;45688 B16704.219;33970 B16704.263;36228 B16704.220;41952 B16704.242;42286 B16704.221;45338 B16704.254;45698 B16704.222;46396 B16704.243;46511 B16704.223;33970 B16704.259;36228 B16704.224;45338 B16704.244;45698 B16704.225;41952 B16704.255;42286 B16704.226;46396 B16704.245;46511 B16704.227;41960 B16704.260;42304 B16704.228;46410 B16704.246;46533 B16704.229;46410 B16704.256;46533 B16704.230;47310 B16704.247;47325 B16704.231"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-271105) 33554432, degreeTerms% "14610 1;14614 -1;25728 -1;29860 -2;29867 -1;36219 -2;29869 -2;36220 -2;41084 -2;42277 -2;41071 -1;42284 -1;41074 -2;45689 -2;45690 -2;46512 -2;36227 -1;42287 -2;45699 -1;46513 -2;46532 -1;47326 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14614 B16704.199;25728 B16704.200;29860 B16704.201;29867 B16704.202;36219 B16704.203;29869 B16704.204;36220 B16704.205;41084 B16704.206;42277 B16704.207;29860 B16704.208;41071 B16704.209;36219 B16704.265;42284 B16704.211;41074 B16704.266;45689 B16704.213;45690 B16704.267;46512 B16704.215;29869 B16704.268;41074 B16704.217;41084 B16704.218;45690 B16704.219;36227 B16704.220;42287 B16704.221;45699 B16704.222;46513 B16704.223;36220 B16704.224;45689 B16704.225;42277 B16704.226;46512 B16704.269;42287 B16704.270;46532 B16704.229;46513 B16704.230;47326 B16704.231"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-355813) 67108864, degreeTerms% "14610 1;14612 -1;27018 -1;29860 -1;33941 -1;36219 -1;33942 -1;36220 -1;41928 -1;42277 -1;38842 -1;41071 -1;41951 -1;42284 -1;45315 -2;45689 -2;46397 -2;46512 -2;38847 -1;41074 -1;45318 -1;45690 -1;41953 -1;42287 -1;46398 -1;46513 -1;46409 -1;46532 -1;47311 -1;47326 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14612 B16704.271;27018 B16704.232;29860 B16704.201;33941 B16704.233;36219 B16704.203;33942 B16704.234;36220 B16704.205;41928 B16704.235;42277 B16704.207;38842 B16704.236;41071 B16704.209;41951 B16704.237;42284 B16704.211;45315 B16704.238;45689 B16704.213;46397 B16704.239;46512 B16704.215;38847 B16704.240;41074 B16704.217;45318 B16704.241;45690 B16704.219;41953 B16704.242;42287 B16704.221;46398 B16704.243;46513 B16704.223;45315 B16704.244;45689 B16704.225;46397 B16704.272;46512 B16704.269;46409 B16704.246;46532 B16704.229;47311 B16704.247;47326 B16704.231"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-337399) 33554432, degreeTerms% "14610 1;14613 -1;27037 -1;29867 -1;33941 -2;36219 -2;38867 -2;41084 -2;41928 -2;42277 -2;41951 -1;42284 -1;45318 -2;45690 -2;46397 -2;46512 -2;45344 -1;45699 -1;46398 -2;46513 -2;47311 -1;47326 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14613 B16704.199;27037 B16704.249;29867 B16704.202;33941 B16704.233;36219 B16704.203;38867 B16704.250;41084 B16704.206;41928 B16704.235;42277 B16704.207;33941 B16704.273;36219 B16704.265;41951 B16704.237;42284 B16704.211;45318 B16704.274;45690 B16704.267;46397 B16704.239;46512 B16704.215;38867 B16704.253;41084 B16704.218;45318 B16704.241;45690 B16704.219;45344 B16704.254;45699 B16704.222;46398 B16704.243;46513 B16704.223;41928 B16704.255;42277 B16704.226;46397 B16704.272;46512 B16704.269;46398 B16704.256;46513 B16704.230;47311 B16704.247;47326 B16704.231"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (4049) 16777216, degreeTerms% "14610 1;14611 -1;27039 -1;29869 -1;33942 -1;36220 -1;38867 -1;41084 -1;41928 -1;42277 -1;38847 -1;41074 -1;45315 -1;45689 -1;45318 -1;45690 -1;46397 -1;46512 -1;33969 -1;36227 -1;41953 -2;42287 -2;45344 -1;45699 -1;46398 -2;46513 -2;46409 -1;46532 -1;47311 -1;47326 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14611 B16704.271;27039 B16704.262;29869 B16704.204;33942 B16704.234;36220 B16704.205;38867 B16704.250;41084 B16704.206;41928 B16704.235;42277 B16704.207;38847 B16704.275;41074 B16704.266;45315 B16704.238;45689 B16704.213;45318 B16704.274;45690 B16704.267;46397 B16704.239;46512 B16704.215;33969 B16704.263;36227 B16704.220;41953 B16704.242;42287 B16704.221;45344 B16704.254;45699 B16704.222;46398 B16704.243;46513 B16704.223;41953 B16704.276;42287 B16704.270;46409 B16704.246;46532 B16704.229;46398 B16704.256;46513 B16704.230;47311 B16704.247;47326 B16704.231"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-355813) 67108864, degreeTerms% "14610 1;14612 -1;27018 -1;29860 -1;38842 -1;41071 -1;33941 -1;36219 -1;41951 -1;42284 -1;38847 -1;41074 -1;45315 -2;45689 -2;45318 -1;45690 -1;46397 -2;46512 -2;33942 -1;36220 -1;41928 -1;42277 -1;41953 -1;42287 -1;46409 -1;46532 -1;46398 -1;46513 -1;47311 -1;47326 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14612 B16704.271;27018 B16704.232;29860 B16704.201;33941 B16704.233;36219 B16704.203;33942 B16704.234;36220 B16704.205;41928 B16704.235;42277 B16704.207;38842 B16704.236;41071 B16704.209;41951 B16704.237;42284 B16704.211;45315 B16704.238;45689 B16704.213;46397 B16704.239;46512 B16704.215;38847 B16704.240;41074 B16704.217;45318 B16704.241;45690 B16704.219;41953 B16704.242;42287 B16704.221;46398 B16704.243;46513 B16704.223;45315 B16704.244;45689 B16704.225;46397 B16704.272;46512 B16704.269;46409 B16704.246;46532 B16704.229;47311 B16704.247;47326 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4049) 16777216, degreeTerms% "14610 1;14611 -1;27039 -1;29869 -1;38847 -1;41074 -1;38867 -1;41084 -1;45318 -1;45690 -1;33969 -1;36227 -1;41953 -2;42287 -2;45344 -1;45699 -1;46398 -2;46513 -2;33942 -1;36220 -1;45315 -1;45689 -1;41928 -1;42277 -1;46397 -1;46512 -1;46409 -1;46532 -1;47311 -1;47326 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14611 B16704.271;27039 B16704.262;29869 B16704.204;33942 B16704.234;36220 B16704.205;38867 B16704.250;41084 B16704.206;41928 B16704.235;42277 B16704.207;38847 B16704.275;41074 B16704.266;45315 B16704.238;45689 B16704.213;45318 B16704.274;45690 B16704.267;46397 B16704.239;46512 B16704.215;33969 B16704.263;36227 B16704.220;41953 B16704.242;42287 B16704.221;45344 B16704.254;45699 B16704.222;46398 B16704.243;46513 B16704.223;41953 B16704.276;42287 B16704.270;46409 B16704.246;46532 B16704.229;46398 B16704.256;46513 B16704.230;47311 B16704.247;47326 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-721049) 67108864, degreeTerms% "14615 1;14621 -1;25730 -1;29862 -1;29874 -1;36221 -1;29875 -1;36222 -1;41089 -1;42279 -1;29880 -1;41076 -1;36231 -1;42291 -1;41096 -1;45691 -1;45702 -1;46515 -1;29885 -1;41077 -1;41098 -1;45692 -1;36233 -1;42293 -1;45703 -1;46516 -1;36237 -1;45708 -1;42306 -1;46538 -1;42312 -1;46542 -1;46546 -1;47330 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14621 B16704.199;25730 B16704.200;29862 B16704.201;29874 B16704.202;36221 B16704.203;29875 B16704.204;36222 B16704.205;41089 B16704.206;42279 B16704.207;29880 B16704.208;41076 B16704.209;36231 B16704.210;42291 B16704.211;41096 B16704.212;45691 B16704.213;45702 B16704.214;46515 B16704.215;29885 B16704.216;41077 B16704.217;41098 B16704.218;45692 B16704.219;36233 B16704.220;42293 B16704.221;45703 B16704.222;46516 B16704.223;36237 B16704.224;45708 B16704.225;42306 B16704.226;46538 B16704.227;42312 B16704.228;46542 B16704.229;46546 B16704.230;47330 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-992237) 67108864, degreeTerms% "14615 1;14620 -1;27015 -1;29862 -1;33933 -1;36221 -1;33934 -1;36222 -1;41926 -1;42279 -1;38833 -1;41076 -1;41954 -1;42291 -1;45297 -1;45691 -1;46400 -1;46515 -1;38840 -1;41077 -1;45310 -1;45692 -1;41956 -1;42293 -1;46401 -1;46516 -1;45304 -1;45708 -1;46415 -1;46538 -1;46419 -1;46542 -1;47315 -1;47330 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14620 B16704.199;27015 B16704.232;29862 B16704.201;33933 B16704.233;36221 B16704.203;33934 B16704.234;36222 B16704.205;41926 B16704.235;42279 B16704.207;38833 B16704.236;41076 B16704.209;41954 B16704.237;42291 B16704.211;45297 B16704.238;45691 B16704.213;46400 B16704.239;46515 B16704.215;38840 B16704.240;41077 B16704.217;45310 B16704.241;45692 B16704.219;41956 B16704.242;42293 B16704.221;46401 B16704.243;46516 B16704.223;45304 B16704.244;45708 B16704.225;46415 B16704.245;46538 B16704.227;46419 B16704.246;46542 B16704.229;47315 B16704.247;47330 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-348743) 33554432, degreeTerms% "14615 1;14619 -1;27040 -1;29874 -1;33933 -1;36221 -1;38868 -1;41089 -1;41926 -1;42279 -1;33951 -1;36231 -1;41954 -1;42291 -1;45327 -1;45702 -1;46400 -1;46515 -1;38871 -1;41098 -1;45310 -1;45692 -1;45345 -1;45703 -1;46401 -1;46516 -1;41943 -1;42306 -1;46415 -1;46538 -1;46423 -1;46546 -1;47315 -1;47330 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14619 B16704.199;27040 B16704.249;29874 B16704.202;33933 B16704.233;36221 B16704.203;38868 B16704.250;41089 B16704.206;41926 B16704.235;42279 B16704.207;33951 B16704.273;36231 B16704.210;41954 B16704.237;42291 B16704.211;45327 B16704.274;45702 B16704.214;46400 B16704.239;46515 B16704.215;38871 B16704.253;41098 B16704.218;45310 B16704.241;45692 B16704.219;45345 B16704.254;45703 B16704.222;46401 B16704.243;46516 B16704.223;41943 B16704.255;42306 B16704.226;46415 B16704.245;46538 B16704.227;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1674075) 67108864, degreeTerms% "14615 1;14618 -1;27041 -1;29875 -1;33934 -1;36222 -1;38868 -1;41089 -1;41926 -1;42279 -1;38856 -1;41096 -1;45297 -1;45691 -1;45327 -1;45702 -1;46400 -1;46515 -1;33971 -1;36233 -1;41956 -1;42293 -1;45345 -1;45703 -1;46401 -1;46516 -1;41965 -1;42312 -1;46419 -1;46542 -1;46423 -1;46546 -1;47315 -1;47330 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14618 B16704.199;27041 B16704.262;29875 B16704.204;33934 B16704.234;36222 B16704.205;38868 B16704.250;41089 B16704.206;41926 B16704.235;42279 B16704.207;38856 B16704.275;41096 B16704.212;45297 B16704.238;45691 B16704.213;45327 B16704.274;45702 B16704.214;46400 B16704.239;46515 B16704.215;33971 B16704.263;36233 B16704.220;41956 B16704.242;42293 B16704.221;45345 B16704.254;45703 B16704.222;46401 B16704.243;46516 B16704.223;41965 B16704.260;42312 B16704.228;46419 B16704.246;46542 B16704.229;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1190087) 67108864, degreeTerms% "14615 1;14617 -1;27026 -1;29880 -1;38833 -1;41076 -1;33951 -1;36231 -1;41954 -1;42291 -1;38856 -1;41096 -1;45297 -1;45691 -1;45327 -1;45702 -1;46400 -1;46515 -1;33960 -1;36237 -1;45304 -1;45708 -1;41943 -1;42306 -1;46415 -1;46538 -1;41965 -1;42312 -1;46419 -1;46542 -1;46423 -1;46546 -1;47315 -1;47330 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14617 B16704.199;27026 B16704.257;29880 B16704.208;38833 B16704.236;41076 B16704.209;33951 B16704.273;36231 B16704.210;41954 B16704.237;42291 B16704.211;38856 B16704.275;41096 B16704.212;45297 B16704.238;45691 B16704.213;45327 B16704.274;45702 B16704.214;46400 B16704.239;46515 B16704.215;33960 B16704.259;36237 B16704.224;45304 B16704.244;45708 B16704.225;41943 B16704.255;42306 B16704.226;46415 B16704.245;46538 B16704.227;41965 B16704.260;42312 B16704.228;46419 B16704.246;46542 B16704.229;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-289129) 16777216, degreeTerms% "14615 1;14616 -1;27047 -1;29885 -1;38840 -1;41077 -1;38871 -1;41098 -1;45310 -1;45692 -1;33971 -1;36233 -1;41956 -1;42293 -1;45345 -1;45703 -1;46401 -1;46516 -1;33960 -1;36237 -1;45304 -1;45708 -1;41943 -1;42306 -1;46415 -1;46538 -1;41965 -1;42312 -1;46419 -1;46542 -1;46423 -1;46546 -1;47315 -1;47330 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14616 B16704.199;27047 B16704.264;29885 B16704.216;38840 B16704.240;41077 B16704.217;38871 B16704.253;41098 B16704.218;45310 B16704.241;45692 B16704.219;33971 B16704.263;36233 B16704.220;41956 B16704.242;42293 B16704.221;45345 B16704.254;45703 B16704.222;46401 B16704.243;46516 B16704.223;33960 B16704.259;36237 B16704.224;45304 B16704.244;45708 B16704.225;41943 B16704.255;42306 B16704.226;46415 B16704.245;46538 B16704.227;41965 B16704.260;42312 B16704.228;46419 B16704.246;46542 B16704.229;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-923919) 67108864, degreeTerms% "14622 1;14626 -1;25731 -1;29864 -1;29871 -2;36223 -2;41086 -1;42280 -1;29884 -2;41081 -2;36230 -2;42289 -2;41094 -2;45693 -2;45700 -2;46518 -2;36239 -1;45711 -1;42310 -2;46536 -2;46548 -1;47331 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14626 B16704.199;25731 B16704.200;29864 B16704.201;29871 B16704.202;36223 B16704.203;29871 B16704.204;36223 B16704.205;41086 B16704.206;42280 B16704.207;29884 B16704.208;41081 B16704.209;36230 B16704.210;42289 B16704.211;41094 B16704.212;45693 B16704.213;45700 B16704.214;46518 B16704.215;29884 B16704.216;41081 B16704.217;41094 B16704.218;45693 B16704.219;36230 B16704.220;42289 B16704.221;45700 B16704.222;46518 B16704.223;36239 B16704.224;45711 B16704.225;42310 B16704.226;46536 B16704.227;42310 B16704.228;46536 B16704.229;46548 B16704.230;47331 B16704.231"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-559143) 67108864, degreeTerms% "14622 1;14625 -1;27019 -1;29864 -1;33937 -2;36223 -2;41929 -1;42280 -1;38848 -2;41081 -2;41941 -2;42289 -2;45313 -2;45693 -2;46403 -2;46518 -2;45339 -1;45711 -1;46413 -2;46536 -2;47316 -1;47331 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14625 B16704.199;27019 B16704.232;29864 B16704.201;33937 B16704.233;36223 B16704.203;33937 B16704.234;36223 B16704.205;41929 B16704.235;42280 B16704.207;38848 B16704.236;41081 B16704.209;41941 B16704.237;42289 B16704.211;45313 B16704.238;45693 B16704.213;46403 B16704.239;46518 B16704.215;38848 B16704.240;41081 B16704.217;45313 B16704.241;45693 B16704.219;41941 B16704.242;42289 B16704.221;46403 B16704.243;46518 B16704.223;45339 B16704.244;45711 B16704.225;46413 B16704.245;46536 B16704.227;46413 B16704.246;46536 B16704.229;47316 B16704.247;47331 B16704.231"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-807145) 67108864, degreeTerms% "14622 1;14624 -1;27024 -1;29871 -1;33937 -1;36223 -1;38836 -1;41086 -1;41929 -1;42280 -1;33958 -1;36230 -1;41941 -1;42289 -1;45306 -2;45700 -2;46403 -2;46518 -2;38855 -1;41094 -1;45313 -1;45693 -1;41963 -1;42310 -1;46413 -1;46536 -1;46425 -1;46548 -1;47316 -1;47331 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14624 B16704.248;27024 B16704.249;29871 B16704.202;33937 B16704.233;36223 B16704.203;38836 B16704.250;41086 B16704.206;41929 B16704.235;42280 B16704.207;33958 B16704.251;36230 B16704.210;41941 B16704.237;42289 B16704.211;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B16704.215;38855 B16704.253;41094 B16704.218;45313 B16704.241;45693 B16704.219;45306 B16704.254;45700 B16704.222;46403 B16704.243;46518 B16704.223;41963 B16704.255;42310 B16704.226;46413 B16704.245;46536 B16704.227;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-807145) 67108864, degreeTerms% "14622 1;14624 -1;27024 -1;29871 -1;33937 -1;36223 -1;38836 -1;41086 -1;41929 -1;42280 -1;38855 -1;41094 -1;45313 -1;45693 -1;45306 -2;45700 -2;46403 -2;46518 -2;33958 -1;36230 -1;41941 -1;42289 -1;41963 -1;42310 -1;46413 -1;46536 -1;46425 -1;46548 -1;47316 -1;47331 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14624 B16704.248;27024 B16704.249;29871 B16704.202;33937 B16704.233;36223 B16704.203;38836 B16704.250;41086 B16704.206;41929 B16704.235;42280 B16704.207;33958 B16704.251;36230 B16704.210;41941 B16704.237;42289 B16704.211;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B16704.215;38855 B16704.253;41094 B16704.218;45313 B16704.241;45693 B16704.219;45306 B16704.254;45700 B16704.222;46403 B16704.243;46518 B16704.223;41963 B16704.255;42310 B16704.226;46413 B16704.245;46536 B16704.227;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-806009) 33554432, degreeTerms% "14622 1;14623 -1;27046 -1;29884 -1;38848 -1;41081 -1;33958 -1;36230 -1;41941 -1;42289 -1;38855 -1;41094 -1;45313 -1;45693 -1;45306 -1;45700 -1;46403 -1;46518 -1;33973 -1;36239 -1;45339 -1;45711 -1;41963 -2;42310 -2;46413 -2;46536 -2;46425 -1;46548 -1;47316 -1;47331 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14623 B16704.248;27046 B16704.257;29884 B16704.208;38848 B16704.236;41081 B16704.209;33958 B16704.251;36230 B16704.210;41941 B16704.237;42289 B16704.211;38855 B16704.258;41094 B16704.212;45313 B16704.238;45693 B16704.213;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B16704.215;33973 B16704.259;36239 B16704.224;45339 B16704.244;45711 B16704.225;41963 B16704.255;42310 B16704.226;46413 B16704.245;46536 B16704.227;41963 B16704.260;42310 B16704.228;46413 B16704.246;46536 B16704.229;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-806009) 33554432, degreeTerms% "14622 1;14623 -1;27046 -1;29884 -1;38848 -1;41081 -1;38855 -1;41094 -1;45313 -1;45693 -1;33958 -1;36230 -1;41941 -1;42289 -1;45306 -1;45700 -1;46403 -1;46518 -1;33973 -1;36239 -1;45339 -1;45711 -1;41963 -2;42310 -2;46413 -2;46536 -2;46425 -1;46548 -1;47316 -1;47331 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14623 B16704.248;27046 B16704.257;29884 B16704.208;38848 B16704.236;41081 B16704.209;33958 B16704.251;36230 B16704.210;41941 B16704.237;42289 B16704.211;38855 B16704.258;41094 B16704.212;45313 B16704.238;45693 B16704.213;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B16704.215;33973 B16704.259;36239 B16704.224;45339 B16704.244;45711 B16704.225;41963 B16704.255;42310 B16704.226;46413 B16704.245;46536 B16704.227;41963 B16704.260;42310 B16704.228;46413 B16704.246;46536 B16704.229;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1138183) 67108864, degreeTerms% "14627 1;14633 -1;25732 -1;29865 -1;29872 -1;36224 -1;29876 -1;36225 -1;41087 -1;42282 -1;29883 -1;41082 -1;36229 -1;42290 -1;41099 -1;45694 -1;45701 -1;46519 -1;29881 -1;41079 -1;41093 -1;45695 -1;36232 -1;42295 -1;45704 -1;46522 -1;36236 -1;45710 -1;42308 -1;46535 -1;42307 -1;46539 -1;46545 -1;47332 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14633 B16704.199;25732 B16704.200;29865 B16704.201;29872 B16704.202;36224 B16704.203;29876 B16704.204;36225 B16704.205;41087 B16704.206;42282 B16704.207;29883 B16704.208;41082 B16704.209;36229 B16704.210;42290 B16704.211;41099 B16704.212;45694 B16704.213;45701 B16704.214;46519 B16704.215;29881 B16704.216;41079 B16704.217;41093 B16704.218;45695 B16704.219;36232 B16704.220;42295 B16704.221;45704 B16704.222;46522 B16704.223;36236 B16704.277;45710 B16704.278;42308 B16704.226;46535 B16704.227;42307 B16704.228;46539 B16704.229;46545 B16704.279;47332 B16704.231"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1186577) 67108864, degreeTerms% "14627 1;14632 -1;27020 -1;29865 -1;33938 -1;36224 -1;33943 -1;36225 -1;41931 -1;42282 -1;38849 -1;41082 -1;41942 -1;42290 -1;45319 -1;45694 -1;46404 -1;46519 -1;38843 -1;41079 -1;45301 -1;45695 -1;41958 -1;42295 -1;46407 -1;46522 -1;45324 -1;45710 -1;46412 -1;46535 -1;46416 -1;46539 -1;47317 -1;47332 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14632 B16704.199;27020 B16704.232;29865 B16704.201;33938 B16704.233;36224 B16704.203;33943 B16704.234;36225 B16704.205;41931 B16704.235;42282 B16704.207;38849 B16704.236;41082 B16704.209;41942 B16704.280;42290 B16704.211;45319 B16704.238;45694 B16704.213;46404 B16704.239;46519 B16704.215;38843 B16704.240;41079 B16704.217;45301 B16704.281;45695 B16704.219;41958 B16704.242;42295 B16704.221;46407 B16704.243;46522 B16704.223;45324 B16704.282;45710 B16704.278;46412 B16704.245;46535 B16704.227;46416 B16704.246;46539 B16704.229;47317 B16704.247;47332 B16704.231"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-117309) 8388608, degreeTerms% "14627 1;14631 -1;27025 -1;29872 -1;33938 -1;36224 -1;38854 -1;41087 -1;41931 -1;42282 -1;33950 -1;36229 -1;41942 -1;42290 -1;45326 -1;45701 -1;46404 -1;46519 -1;38837 -1;41093 -1;45301 -1;45695 -1;45307 -1;45704 -1;46407 -1;46522 -1;41961 -1;42308 -1;46412 -1;46535 -1;46422 -1;46545 -1;47317 -1;47332 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14631 B16704.199;27025 B16704.283;29872 B16704.202;33938 B16704.233;36224 B16704.203;38854 B16704.250;41087 B16704.206;41931 B16704.235;42282 B16704.207;33950 B16704.251;36229 B16704.210;41942 B16704.280;42290 B16704.211;45326 B16704.252;45701 B16704.214;46404 B16704.239;46519 B16704.215;38837 B16704.253;41093 B16704.218;45301 B16704.281;45695 B16704.219;45307 B16704.284;45704 B16704.222;46407 B16704.243;46522 B16704.223;41961 B16704.255;42308 B16704.226;46412 B16704.245;46535 B16704.227;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1317745) 67108864, degreeTerms% "14627 1;14630 -1;27042 -1;29876 -1;33943 -1;36225 -1;38854 -1;41087 -1;41931 -1;42282 -1;38872 -1;41099 -1;45319 -1;45694 -1;45326 -1;45701 -1;46404 -1;46519 -1;33959 -1;36232 -1;41958 -1;42295 -1;45307 -1;45704 -1;46407 -1;46522 -1;41944 -1;42307 -1;46416 -1;46539 -1;46422 -1;46545 -1;47317 -1;47332 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14630 B16704.199;27042 B16704.262;29876 B16704.204;33943 B16704.234;36225 B16704.205;38854 B16704.250;41087 B16704.206;41931 B16704.235;42282 B16704.207;38872 B16704.258;41099 B16704.212;45319 B16704.238;45694 B16704.213;45326 B16704.252;45701 B16704.214;46404 B16704.239;46519 B16704.215;33959 B16704.286;36232 B16704.220;41958 B16704.242;42295 B16704.221;45307 B16704.284;45704 B16704.222;46407 B16704.243;46522 B16704.223;41944 B16704.276;42307 B16704.228;46416 B16704.246;46539 B16704.229;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-581453) 33554432, degreeTerms% "14627 1;14629 -1;27045 -1;29883 -1;38849 -1;41082 -1;33950 -1;36229 -1;41942 -1;42290 -1;38872 -1;41099 -1;45319 -1;45694 -1;45326 -1;45701 -1;46404 -1;46519 -1;33952 -1;36236 -1;45324 -1;45710 -1;41961 -1;42308 -1;46412 -1;46535 -1;41944 -1;42307 -1;46416 -1;46539 -1;46422 -1;46545 -1;47317 -1;47332 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14629 B16704.199;27045 B16704.257;29883 B16704.208;38849 B16704.236;41082 B16704.209;33950 B16704.251;36229 B16704.210;41942 B16704.280;42290 B16704.211;38872 B16704.258;41099 B16704.212;45319 B16704.238;45694 B16704.213;45326 B16704.252;45701 B16704.214;46404 B16704.239;46519 B16704.215;33952 B16704.287;36236 B16704.277;45324 B16704.282;45710 B16704.278;41961 B16704.255;42308 B16704.226;46412 B16704.245;46535 B16704.227;41944 B16704.276;42307 B16704.228;46416 B16704.246;46539 B16704.229;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1466013) 67108864, degreeTerms% "14627 1;14628 -1;27027 -1;29881 -1;38843 -1;41079 -1;38837 -1;41093 -1;45301 -1;45695 -1;33959 -1;36232 -1;41958 -1;42295 -1;45307 -1;45704 -1;46407 -1;46522 -1;33952 -1;36236 -1;45324 -1;45710 -1;41961 -1;42308 -1;46412 -1;46535 -1;41944 -1;42307 -1;46416 -1;46539 -1;46422 -1;46545 -1;47317 -1;47332 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14628 B16704.199;27027 B16704.288;29881 B16704.216;38843 B16704.240;41079 B16704.217;38837 B16704.253;41093 B16704.218;45301 B16704.281;45695 B16704.219;33959 B16704.286;36232 B16704.220;41958 B16704.242;42295 B16704.221;45307 B16704.284;45704 B16704.222;46407 B16704.243;46522 B16704.223;33952 B16704.287;36236 B16704.277;45324 B16704.282;45710 B16704.278;41961 B16704.255;42308 B16704.226;46412 B16704.245;46535 B16704.227;41944 B16704.276;42307 B16704.228;46416 B16704.246;46539 B16704.229;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-186919) 16777216, degreeTerms% "14634 1;14638 -1;25735 -1;29891 -2;29900 -1;36240 -2;29902 -2;36245 -2;41119 -2;42318 -2;41105 -1;42325 -1;41109 -2;45713 -2;45721 -2;46558 -2;36250 -1;42332 -2;45725 -1;46565 -2;46573 -1;47333 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14638 B16704.199;25735 B16704.200;29891 B16704.201;29900 B16704.202;36240 B16704.203;29902 B16704.204;36245 B16704.205;41119 B16704.206;42318 B16704.207;29891 B16704.208;41105 B16704.209;36240 B16704.265;42325 B16704.211;41109 B16704.266;45713 B16704.213;45721 B16704.267;46558 B16704.215;29902 B16704.268;41109 B16704.217;41119 B16704.218;45721 B16704.219;36250 B16704.220;42332 B16704.221;45725 B16704.222;46565 B16704.223;36245 B16704.224;45713 B16704.225;42318 B16704.226;46558 B16704.269;42332 B16704.270;46573 B16704.229;46565 B16704.230;47333 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-163551) 16777216, degreeTerms% "14634 1;14636 -1;27021 -1;29891 -1;33944 -1;36240 -1;33954 -1;36245 -1;41939 -1;42318 -1;38832 -1;41105 -1;41966 -1;42325 -1;45296 -2;45713 -2;46435 -2;46558 -2;38850 -1;41109 -1;45320 -1;45721 -1;41973 -1;42332 -1;46442 -1;46565 -1;46450 -1;46573 -1;47318 -1;47333 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14636 B16704.271;27021 B16704.232;29891 B16704.201;33944 B16704.233;36240 B16704.203;33954 B16704.234;36245 B16704.205;41939 B16704.235;42318 B16704.207;38832 B16704.236;41105 B16704.209;41966 B16704.237;42325 B16704.211;45296 B16704.238;45713 B16704.213;46435 B16704.239;46558 B16704.215;38850 B16704.240;41109 B16704.217;45320 B16704.241;45721 B16704.219;41973 B16704.242;42332 B16704.221;46442 B16704.243;46565 B16704.223;45296 B16704.244;45713 B16704.225;46435 B16704.272;46558 B16704.269;46450 B16704.246;46573 B16704.229;47318 B16704.247;47333 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-956079) 67108864, degreeTerms% "14634 1;14637 -1;27048 -1;29900 -1;33944 -2;36240 -2;38873 -2;41119 -2;41939 -2;42318 -2;41966 -1;42325 -1;45320 -2;45721 -2;46435 -2;46558 -2;45346 -1;45725 -1;46442 -2;46565 -2;47318 -1;47333 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14637 B16704.199;27048 B16704.249;29900 B16704.202;33944 B16704.233;36240 B16704.203;38873 B16704.250;41119 B16704.206;41939 B16704.235;42318 B16704.207;33944 B16704.273;36240 B16704.265;41966 B16704.237;42325 B16704.211;45320 B16704.274;45721 B16704.267;46435 B16704.239;46558 B16704.215;38873 B16704.253;41119 B16704.218;45320 B16704.241;45721 B16704.219;45346 B16704.254;45725 B16704.222;46442 B16704.243;46565 B16704.223;41939 B16704.255;42318 B16704.226;46435 B16704.272;46558 B16704.269;46442 B16704.256;46565 B16704.230;47318 B16704.247;47333 B16704.231"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-172961) 16777216, degreeTerms% "14634 1;14635 -1;27050 -1;29902 -1;33954 -1;36245 -1;38873 -1;41119 -1;41939 -1;42318 -1;38850 -1;41109 -1;45296 -1;45713 -1;45320 -1;45721 -1;46435 -1;46558 -1;33974 -1;36250 -1;41973 -2;42332 -2;45346 -1;45725 -1;46442 -2;46565 -2;46450 -1;46573 -1;47318 -1;47333 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14635 B16704.271;27050 B16704.262;29902 B16704.204;33954 B16704.234;36245 B16704.205;38873 B16704.250;41119 B16704.206;41939 B16704.235;42318 B16704.207;38850 B16704.275;41109 B16704.266;45296 B16704.238;45713 B16704.213;45320 B16704.274;45721 B16704.267;46435 B16704.239;46558 B16704.215;33974 B16704.263;36250 B16704.220;41973 B16704.242;42332 B16704.221;45346 B16704.254;45725 B16704.222;46442 B16704.243;46565 B16704.223;41973 B16704.276;42332 B16704.270;46450 B16704.246;46573 B16704.229;46442 B16704.256;46565 B16704.230;47318 B16704.247;47333 B16704.231"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-163551) 16777216, degreeTerms% "14634 1;14636 -1;27021 -1;29891 -1;38832 -1;41105 -1;33944 -1;36240 -1;41966 -1;42325 -1;38850 -1;41109 -1;45296 -2;45713 -2;45320 -1;45721 -1;46435 -2;46558 -2;33954 -1;36245 -1;41939 -1;42318 -1;41973 -1;42332 -1;46450 -1;46573 -1;46442 -1;46565 -1;47318 -1;47333 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14636 B16704.271;27021 B16704.232;29891 B16704.201;33944 B16704.233;36240 B16704.203;33954 B16704.234;36245 B16704.205;41939 B16704.235;42318 B16704.207;38832 B16704.236;41105 B16704.209;41966 B16704.237;42325 B16704.211;45296 B16704.238;45713 B16704.213;46435 B16704.239;46558 B16704.215;38850 B16704.240;41109 B16704.217;45320 B16704.241;45721 B16704.219;41973 B16704.242;42332 B16704.221;46442 B16704.243;46565 B16704.223;45296 B16704.244;45713 B16704.225;46435 B16704.272;46558 B16704.269;46450 B16704.246;46573 B16704.229;47318 B16704.247;47333 B16704.231"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-172961) 16777216, degreeTerms% "14634 1;14635 -1;27050 -1;29902 -1;38850 -1;41109 -1;38873 -1;41119 -1;45320 -1;45721 -1;33974 -1;36250 -1;41973 -2;42332 -2;45346 -1;45725 -1;46442 -2;46565 -2;33954 -1;36245 -1;45296 -1;45713 -1;41939 -1;42318 -1;46435 -1;46558 -1;46450 -1;46573 -1;47318 -1;47333 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14635 B16704.271;27050 B16704.262;29902 B16704.204;33954 B16704.234;36245 B16704.205;38873 B16704.250;41119 B16704.206;41939 B16704.235;42318 B16704.207;38850 B16704.275;41109 B16704.266;45296 B16704.238;45713 B16704.213;45320 B16704.274;45721 B16704.267;46435 B16704.239;46558 B16704.215;33974 B16704.263;36250 B16704.220;41973 B16704.242;42332 B16704.221;45346 B16704.254;45725 B16704.222;46442 B16704.243;46565 B16704.223;41973 B16704.276;42332 B16704.270;46450 B16704.246;46573 B16704.229;46442 B16704.256;46565 B16704.230;47318 B16704.247;47333 B16704.231"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1466343) 33554432, degreeTerms% "14639 1;14643 -1;25736 -1;29892 -1;29901 -2;36241 -2;41120 -1;42319 -1;29896 -2;41106 -2;36244 -2;42327 -2;41114 -2;45715 -2;45723 -2;46559 -2;36247 -1;45718 -1;42324 -2;46564 -2;46566 -1;47334 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14643 B16704.199;25736 B16704.200;29892 B16704.201;29901 B16704.202;36241 B16704.203;29901 B16704.204;36241 B16704.205;41120 B16704.206;42319 B16704.207;29896 B16704.208;41106 B16704.209;36244 B16704.265;42327 B16704.211;41114 B16704.266;45715 B16704.213;45723 B16704.267;46559 B16704.215;29896 B16704.216;41106 B16704.217;41114 B16704.289;45715 B16704.219;36244 B16704.290;42327 B16704.221;45723 B16704.291;46559 B16704.223;36247 B16704.224;45718 B16704.225;42324 B16704.226;46564 B16704.269;42324 B16704.228;46564 B16704.292;46566 B16704.230;47334 B16704.231"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1645507) 33554432, degreeTerms% "14639 1;14642 -1;27022 -1;29892 -1;33945 -2;36241 -2;41940 -1;42319 -1;38834 -2;41106 -2;41968 -2;42327 -2;45298 -2;45715 -2;46436 -2;46559 -2;45300 -1;45718 -1;46441 -2;46564 -2;47319 -1;47334 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14642 B16704.199;27022 B16704.232;29892 B16704.201;33945 B16704.233;36241 B16704.203;33945 B16704.234;36241 B16704.205;41940 B16704.235;42319 B16704.207;38834 B16704.236;41106 B16704.209;41968 B16704.237;42327 B16704.211;45298 B16704.238;45715 B16704.213;46436 B16704.239;46559 B16704.215;38834 B16704.240;41106 B16704.217;45298 B16704.241;45715 B16704.219;41968 B16704.242;42327 B16704.221;46436 B16704.243;46559 B16704.223;45300 B16704.244;45718 B16704.225;46441 B16704.272;46564 B16704.269;46441 B16704.293;46564 B16704.292;47319 B16704.247;47334 B16704.231"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-13463) 524288, degreeTerms% "14639 1;14641 -1;27049 -1;29901 -1;33945 -1;36241 -1;38874 -1;41120 -1;41940 -1;42319 -1;33953 -1;36244 -1;41968 -1;42327 -1;45328 -2;45723 -2;46436 -2;46559 -2;38858 -1;41114 -1;45298 -1;45715 -1;41949 -1;42324 -1;46441 -1;46564 -1;46443 -1;46566 -1;47319 -1;47334 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14641 B16704.248;27049 B16704.249;29901 B16704.202;33945 B16704.233;36241 B16704.203;38874 B16704.250;41120 B16704.206;41940 B16704.235;42319 B16704.207;33953 B16704.273;36244 B16704.265;41968 B16704.237;42327 B16704.211;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B16704.215;38858 B16704.294;41114 B16704.289;45298 B16704.241;45715 B16704.219;45328 B16704.284;45723 B16704.291;46436 B16704.243;46559 B16704.223;41949 B16704.255;42324 B16704.226;46441 B16704.272;46564 B16704.269;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-13463) 524288, degreeTerms% "14639 1;14641 -1;27049 -1;29901 -1;33945 -1;36241 -1;38874 -1;41120 -1;41940 -1;42319 -1;38858 -1;41114 -1;45298 -1;45715 -1;45328 -2;45723 -2;46436 -2;46559 -2;33953 -1;36244 -1;41968 -1;42327 -1;41949 -1;42324 -1;46441 -1;46564 -1;46443 -1;46566 -1;47319 -1;47334 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14641 B16704.248;27049 B16704.249;29901 B16704.202;33945 B16704.233;36241 B16704.203;38874 B16704.250;41120 B16704.206;41940 B16704.235;42319 B16704.207;33953 B16704.273;36244 B16704.265;41968 B16704.237;42327 B16704.211;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B16704.215;38858 B16704.294;41114 B16704.289;45298 B16704.241;45715 B16704.219;45328 B16704.284;45723 B16704.291;46436 B16704.243;46559 B16704.223;41949 B16704.255;42324 B16704.226;46441 B16704.272;46564 B16704.269;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2376851) 67108864, degreeTerms% "14639 1;14640 -1;27030 -1;29896 -1;38834 -1;41106 -1;33953 -1;36244 -1;41968 -1;42327 -1;38858 -1;41114 -1;45298 -1;45715 -1;45328 -1;45723 -1;46436 -1;46559 -1;33956 -1;36247 -1;45300 -1;45718 -1;41949 -2;42324 -2;46441 -2;46564 -2;46443 -1;46566 -1;47319 -1;47334 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14640 B16704.248;27030 B16704.257;29896 B16704.208;38834 B16704.236;41106 B16704.209;33953 B16704.273;36244 B16704.265;41968 B16704.237;42327 B16704.211;38858 B16704.275;41114 B16704.266;45298 B16704.238;45715 B16704.213;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B16704.215;33956 B16704.259;36247 B16704.224;45300 B16704.244;45718 B16704.225;41949 B16704.255;42324 B16704.226;46441 B16704.272;46564 B16704.269;41949 B16704.260;42324 B16704.228;46441 B16704.293;46564 B16704.292;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2376851) 67108864, degreeTerms% "14639 1;14640 -1;27030 -1;29896 -1;38834 -1;41106 -1;38858 -1;41114 -1;45298 -1;45715 -1;33953 -1;36244 -1;41968 -1;42327 -1;45328 -1;45723 -1;46436 -1;46559 -1;33956 -1;36247 -1;45300 -1;45718 -1;41949 -2;42324 -2;46441 -2;46564 -2;46443 -1;46566 -1;47319 -1;47334 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14640 B16704.248;27030 B16704.257;29896 B16704.208;38834 B16704.236;41106 B16704.209;33953 B16704.273;36244 B16704.265;41968 B16704.237;42327 B16704.211;38858 B16704.275;41114 B16704.266;45298 B16704.238;45715 B16704.213;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B16704.215;33956 B16704.259;36247 B16704.224;45300 B16704.244;45718 B16704.225;41949 B16704.255;42324 B16704.226;46441 B16704.272;46564 B16704.269;41949 B16704.260;42324 B16704.228;46441 B16704.293;46564 B16704.292;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1047285) 33554432, degreeTerms% "14644 1;14648 -1;25737 -1;29894 -2;36242 -1;29895 -2;36243 -2;41108 -2;42320 -2;41111 -1;45716 -2;46560 -1;29903 -1;41113 -2;45722 -1;36249 -2;42322 -2;45717 -2;46561 -2;42333 -1;46569 -2;47335 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14648 B16704.199;25737 B16704.200;29894 B16704.201;29894 B16704.202;36242 B16704.203;29895 B16704.204;36243 B16704.295;41108 B16704.206;42320 B16704.207;29895 B16704.208;41108 B16704.209;36243 B16704.265;42320 B16704.211;41111 B16704.212;45716 B16704.213;45716 B16704.214;46560 B16704.215;29903 B16704.216;41113 B16704.217;41113 B16704.218;45722 B16704.219;36249 B16704.220;42322 B16704.221;45717 B16704.222;46561 B16704.296;36249 B16704.224;45717 B16704.225;42322 B16704.226;46561 B16704.269;42333 B16704.228;46569 B16704.229;46569 B16704.230;47335 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-440015) 16777216, degreeTerms% "14644 1;14647 -1;27028 -1;29894 -1;33947 -1;36242 -1;33948 -1;36243 -1;41945 -2;42320 -2;38838 -1;41108 -1;45302 -1;45716 -1;46437 -1;46560 -1;38857 -1;41113 -1;45322 -1;45722 -1;41947 -1;42322 -1;46438 -2;46561 -2;45308 -1;45717 -1;46446 -1;46569 -1;47320 -1;47335 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14647 B16704.261;27028 B16704.232;29894 B16704.201;33947 B16704.233;36242 B16704.203;33948 B16704.297;36243 B16704.295;41945 B16704.235;42320 B16704.207;38838 B16704.236;41108 B16704.209;41945 B16704.237;42320 B16704.211;45302 B16704.238;45716 B16704.213;46437 B16704.239;46560 B16704.215;38857 B16704.240;41113 B16704.217;45322 B16704.241;45722 B16704.219;41947 B16704.242;42322 B16704.221;46438 B16704.298;46561 B16704.296;45308 B16704.244;45717 B16704.225;46438 B16704.272;46561 B16704.269;46446 B16704.246;46569 B16704.229;47320 B16704.247;47335 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-440015) 16777216, degreeTerms% "14644 1;14647 -1;27028 -1;29894 -1;33947 -1;36242 -1;38838 -1;41108 -1;41945 -2;42320 -2;33948 -1;36243 -1;45302 -1;45716 -1;46437 -1;46560 -1;38857 -1;41113 -1;45322 -1;45722 -1;45308 -1;45717 -1;46438 -2;46561 -2;41947 -1;42322 -1;46446 -1;46569 -1;47320 -1;47335 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14647 B16704.261;27028 B16704.232;29894 B16704.201;33947 B16704.233;36242 B16704.203;33948 B16704.297;36243 B16704.295;41945 B16704.235;42320 B16704.207;38838 B16704.236;41108 B16704.209;41945 B16704.237;42320 B16704.211;45302 B16704.238;45716 B16704.213;46437 B16704.239;46560 B16704.215;38857 B16704.240;41113 B16704.217;45322 B16704.241;45722 B16704.219;41947 B16704.242;42322 B16704.221;46438 B16704.298;46561 B16704.296;45308 B16704.244;45717 B16704.225;46438 B16704.272;46561 B16704.269;46446 B16704.246;46569 B16704.229;47320 B16704.247;47335 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2041581) 67108864, degreeTerms% "14644 1;14646 -1;27029 -1;29895 -1;33948 -1;36243 -1;38838 -1;41108 -1;41945 -1;42320 -1;38852 -1;41111 -1;45302 -2;45716 -2;46437 -1;46560 -1;33961 -1;36249 -1;41947 -1;42322 -1;45308 -1;45717 -1;46438 -1;46561 -1;41974 -1;42333 -1;46446 -2;46569 -2;47320 -1;47335 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14646 B16704.261;27029 B16704.262;29895 B16704.204;33948 B16704.297;36243 B16704.295;38838 B16704.250;41108 B16704.206;41945 B16704.235;42320 B16704.207;38852 B16704.258;41111 B16704.212;45302 B16704.238;45716 B16704.213;45302 B16704.252;45716 B16704.214;46437 B16704.239;46560 B16704.215;33961 B16704.263;36249 B16704.220;41947 B16704.242;42322 B16704.221;45308 B16704.254;45717 B16704.222;46438 B16704.298;46561 B16704.296;41974 B16704.260;42333 B16704.228;46446 B16704.246;46569 B16704.229;46446 B16704.256;46569 B16704.230;47320 B16704.247;47335 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2041581) 67108864, degreeTerms% "14644 1;14646 -1;27029 -1;29895 -1;38838 -1;41108 -1;33948 -1;36243 -1;41945 -1;42320 -1;38852 -1;41111 -1;45302 -2;45716 -2;46437 -1;46560 -1;33961 -1;36249 -1;45308 -1;45717 -1;41947 -1;42322 -1;46438 -1;46561 -1;41974 -1;42333 -1;46446 -2;46569 -2;47320 -1;47335 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14646 B16704.261;27029 B16704.262;29895 B16704.204;33948 B16704.297;36243 B16704.295;38838 B16704.250;41108 B16704.206;41945 B16704.235;42320 B16704.207;38852 B16704.258;41111 B16704.212;45302 B16704.238;45716 B16704.213;45302 B16704.252;45716 B16704.214;46437 B16704.239;46560 B16704.215;33961 B16704.263;36249 B16704.220;41947 B16704.242;42322 B16704.221;45308 B16704.254;45717 B16704.222;46438 B16704.298;46561 B16704.296;41974 B16704.260;42333 B16704.228;46446 B16704.246;46569 B16704.229;46446 B16704.256;46569 B16704.230;47320 B16704.247;47335 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-544069) 33554432, degreeTerms% "14644 1;14645 -1;27051 -1;29903 -1;38857 -2;41113 -2;45322 -1;45722 -1;33961 -2;36249 -2;41947 -2;42322 -2;45308 -2;45717 -2;46438 -2;46561 -2;41974 -1;42333 -1;46446 -2;46569 -2;47320 -1;47335 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14645 B16704.199;27051 B16704.264;29903 B16704.216;38857 B16704.240;41113 B16704.217;38857 B16704.253;41113 B16704.218;45322 B16704.241;45722 B16704.219;33961 B16704.263;36249 B16704.220;41947 B16704.242;42322 B16704.221;45308 B16704.254;45717 B16704.222;46438 B16704.298;46561 B16704.296;33961 B16704.259;36249 B16704.224;45308 B16704.244;45717 B16704.225;41947 B16704.255;42322 B16704.226;46438 B16704.272;46561 B16704.269;41974 B16704.260;42333 B16704.228;46446 B16704.246;46569 B16704.229;46446 B16704.256;46569 B16704.230;47320 B16704.247;47335 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (573465) 33554432, degreeTerms% "14649 1;14652 -1;26282 -1;29988 -1;29999 -1;36251 -1;33336 -1;36267 -1;41186 -2;42454 -2;33353 -1;41198 -1;36276 -1;42478 -1;45108 -1;45774 -1;45781 -2;46609 -2;37230 -1;41236 -1;41243 -1;45800 -1;46364 -1;46629 -1;41254 -1;46388 -1;42501 -1;46651 -1;46659 -1;47346 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14652 B16704.299;26282 B16704.300;29988 B16704.301;29999 B16704.302;36251 B16704.303;33336 B16704.304;36267 B16704.305;41186 B16704.306;42454 B16704.307;33353 B16704.308;41198 B16704.309;36276 B16704.310;42478 B16704.311;45108 B16704.312;45774 B16704.313;45781 B16704.314;46609 B16704.315;37230 B16704.316;41236 B16704.317;41243 B16704.318;45800 B16704.319;41186 B16704.320;42454 B16704.321;46364 B16704.322;46629 B16704.323;41254 B16704.324;46388 B16704.325;42501 B16704.326;46651 B16704.327;45781 B16704.328;46609 B16704.329;46659 B16704.330;47346 B16704.331"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-231737) 33554432, degreeTerms% "14649 1;14653 -1;26303 -1;29988 -2;33367 -2;36251 -2;36267 -1;41236 -2;42454 -2;37245 -1;41198 -2;41263 -2;42478 -2;45774 -1;46388 -2;46609 -2;45126 -1;45800 -2;46629 -1;45809 -1;46651 -2;47346 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14653 B16704.332;26303 B16704.333;29988 B16704.301;33367 B16704.334;36251 B16704.303;29988 B16704.335;36267 B16704.305;41236 B16704.336;42454 B16704.307;37245 B16704.337;41198 B16704.309;41263 B16704.338;42478 B16704.311;41198 B16704.339;45774 B16704.313;46388 B16704.340;46609 B16704.315;33367 B16704.341;41236 B16704.317;45126 B16704.342;45800 B16704.319;36251 B16704.343;42454 B16704.321;45800 B16704.344;46629 B16704.323;41263 B16704.345;46388 B16704.325;45809 B16704.346;46651 B16704.327;42478 B16704.347;46609 B16704.329;46651 B16704.348;47346 B16704.331"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16880
end
