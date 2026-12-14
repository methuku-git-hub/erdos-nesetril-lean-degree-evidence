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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14976
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-945911) 33554432, degreeTerms% "12822 1;12824 -1;25681 -1;28521 -2;29095 -2;33427 -2;35217 -1;38898 -2;39498 -2;29680 -1;38383 -2;35883 -2;39913 -2;44047 -1;44305 -2;44386 -2;40957 -1;45165 -2;45342 -1;42061 -1;45681 -2;45726 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12824 B14976.141;25681 B14976.133;28521 B14976.81;29095 B14976.111;33427 B14976.82;28521 B14976.126;35217 B14976.83;38898 B14976.168;39498 B14976.84;29680 B14976.134;38383 B14976.89;35883 B14976.115;39913 B14976.90;38383 B14976.128;44047 B14976.91;44305 B14976.169;44386 B14976.92;29095 B14976.135;38898 B14976.143;40957 B14976.119;45165 B14976.170;33427 B14976.130;39498 B14976.99;45165 B14976.160;45342 B14976.100;35883 B14976.136;44305 B14976.145;42061 B14976.123;45681 B14976.106;39913 B14976.132;44386 B14976.107;45681 B14976.124;45726 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-464967) 67108864, degreeTerms% "12822 1;12823 -1;22896 -1;31324 -1;38236 -1;44818 -2;23798 -1;32892 -1;44921 -1;29095 -2;38898 -2;40957 -2;45165 -4;33427 -2;39498 -2;45342 -2;35883 -1;44305 -1;42061 -1;45681 -2;39913 -1;44386 -1;45726 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12823 B14976.152;22896 B14976.109;23798 B14976.78;31324 B14976.110;32892 B14976.80;29095 B14976.111;33427 B14976.82;38898 B14976.168;39498 B14976.84;29095 B14976.113;33427 B14976.86;38898 B14976.150;39498 B14976.88;35883 B14976.115;39913 B14976.90;44305 B14976.169;44386 B14976.92;38236 B14976.117;44818 B14976.142;44818 B14976.151;44921 B14976.96;40957 B14976.119;45165 B14976.170;45165 B14976.160;45342 B14976.100;40957 B14976.121;45165 B14976.102;45165 B14976.153;45342 B14976.104;42061 B14976.123;45681 B14976.106;45681 B14976.124;45726 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-395933) 33554432, degreeTerms% "12826 1;12829 -1;22356 -1;23802 -1;25450 -1;32899 -2;28518 -2;33434 -2;35215 -2;39513 -4;38386 -1;39934 -1;44048 -1;44399 -2;31348 -1;44821 -1;44919 -1;38905 -2;45169 -2;45340 -2;44308 -1;45685 -1;45727 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12829 B14976.152;22356 B14976.77;23802 B14976.78;25450 B14976.79;32899 B14976.80;28518 B14976.81;33434 B14976.82;35215 B14976.83;39513 B14976.84;28518 B14976.85;33434 B14976.86;35215 B14976.87;39513 B14976.88;38386 B14976.89;39934 B14976.90;44048 B14976.91;44399 B14976.92;31348 B14976.93;44821 B14976.94;32899 B14976.95;44919 B14976.96;38905 B14976.143;45169 B14976.98;39513 B14976.99;45340 B14976.100;38905 B14976.144;45169 B14976.140;39513 B14976.103;45340 B14976.104;44308 B14976.145;45685 B14976.106;44399 B14976.107;45727 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (235605) 67108864, degreeTerms% "12826 1;12827 -1;22912 -1;23802 -1;31348 -1;32899 -1;29116 -2;33434 -2;38905 -2;39513 -2;35894 -1;39934 -1;44308 -1;44399 -1;38250 -1;44821 -2;44919 -1;40954 -2;45169 -4;45340 -2;42058 -1;45685 -2;45727 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12827 B14976.152;22912 B14976.109;23802 B14976.78;31348 B14976.110;32899 B14976.80;29116 B14976.111;33434 B14976.82;38905 B14976.168;39513 B14976.84;29116 B14976.113;33434 B14976.86;38905 B14976.150;39513 B14976.88;35894 B14976.115;39934 B14976.90;44308 B14976.169;44399 B14976.92;38250 B14976.117;44821 B14976.94;44821 B14976.118;44919 B14976.96;40954 B14976.119;45169 B14976.98;45169 B14976.120;45340 B14976.100;40954 B14976.121;45169 B14976.140;45169 B14976.122;45340 B14976.104;42058 B14976.123;45685 B14976.106;45685 B14976.124;45727 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-395933) 33554432, degreeTerms% "12826 1;12829 -1;22356 -1;25450 -1;31348 -1;32899 -2;28518 -2;35215 -2;38905 -2;39513 -4;38386 -1;44048 -1;44308 -1;44399 -2;23802 -1;44821 -1;44919 -1;33434 -2;45169 -2;45340 -2;39934 -1;45685 -1;45727 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12829 B14976.152;22356 B14976.77;23802 B14976.78;25450 B14976.79;32899 B14976.80;28518 B14976.81;33434 B14976.82;35215 B14976.83;39513 B14976.84;28518 B14976.85;33434 B14976.86;35215 B14976.87;39513 B14976.88;38386 B14976.89;39934 B14976.90;44048 B14976.91;44399 B14976.92;31348 B14976.93;44821 B14976.94;32899 B14976.95;44919 B14976.96;38905 B14976.143;45169 B14976.98;39513 B14976.99;45340 B14976.100;38905 B14976.144;45169 B14976.140;39513 B14976.103;45340 B14976.104;44308 B14976.145;45685 B14976.106;44399 B14976.107;45727 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-430351) 67108864, degreeTerms% "12826 1;12828 -1;25677 -1;28518 -2;29116 -2;33434 -2;35215 -1;38905 -2;39513 -2;29677 -1;38386 -2;35894 -2;39934 -2;44048 -1;44308 -2;44399 -2;40954 -1;45169 -2;45340 -1;42058 -1;45685 -2;45727 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12828 B14976.141;25677 B14976.133;28518 B14976.81;29116 B14976.111;33434 B14976.82;28518 B14976.126;35215 B14976.83;38905 B14976.168;39513 B14976.84;29677 B14976.134;38386 B14976.89;35894 B14976.115;39934 B14976.90;38386 B14976.128;44048 B14976.91;44308 B14976.169;44399 B14976.92;29116 B14976.135;38905 B14976.143;40954 B14976.119;45169 B14976.98;33434 B14976.130;39513 B14976.99;45169 B14976.120;45340 B14976.100;35894 B14976.136;44308 B14976.145;42058 B14976.123;45685 B14976.106;39934 B14976.132;44399 B14976.107;45685 B14976.124;45727 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-430351) 67108864, degreeTerms% "12826 1;12828 -1;25677 -1;28518 -2;29116 -2;33434 -2;35215 -1;38905 -2;39513 -2;29677 -1;38386 -2;35894 -2;39934 -2;44048 -1;44308 -2;44399 -2;40954 -1;45169 -2;45340 -1;42058 -1;45685 -2;45727 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (235605) 67108864, degreeTerms% "12826 1;12827 -1;22912 -1;31348 -1;38250 -1;44821 -2;23802 -1;32899 -1;44919 -1;29116 -2;38905 -2;40954 -2;45169 -4;33434 -2;39513 -2;45340 -2;35894 -1;44308 -1;42058 -1;45685 -2;39934 -1;44399 -1;45727 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12827 B14976.152;22912 B14976.109;23802 B14976.78;31348 B14976.110;32899 B14976.80;29116 B14976.111;33434 B14976.82;38905 B14976.168;39513 B14976.84;29116 B14976.113;33434 B14976.86;38905 B14976.150;39513 B14976.88;35894 B14976.115;39934 B14976.90;44308 B14976.169;44399 B14976.92;38250 B14976.117;44821 B14976.94;44821 B14976.118;44919 B14976.96;40954 B14976.119;45169 B14976.98;45169 B14976.120;45340 B14976.100;40954 B14976.121;45169 B14976.140;45169 B14976.122;45340 B14976.104;42058 B14976.123;45685 B14976.106;45685 B14976.124;45727 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-697089) 67108864, degreeTerms% "12830 1;12835 -1;22357 -1;23803 -1;25480 -1;32900 -1;28599 -2;33440 -2;35352 -2;39514 -2;38395 -1;39943 -1;44050 -1;44400 -1;32389 -1;44823 -1;35513 -1;44976 -1;41015 -2;45171 -2;41673 -2;45470 -2;45635 -1;45736 -1;45853 -1;46009 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12835 B14976.171;22357 B14976.172;23803 B14976.173;25480 B14976.174;32900 B14976.175;28599 B14976.176;33440 B14976.177;35352 B14976.178;39514 B14976.179;28599 B14976.180;33440 B14976.181;35352 B14976.182;39514 B14976.183;38395 B14976.184;39943 B14976.185;44050 B14976.186;44400 B14976.187;32389 B14976.188;44823 B14976.189;35513 B14976.190;44976 B14976.191;41015 B14976.192;45171 B14976.193;41673 B14976.194;45470 B14976.195;41015 B14976.196;45171 B14976.197;41673 B14976.198;45470 B14976.199;45635 B14976.200;45736 B14976.201;45853 B14976.202;46009 B14976.203"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-229667) 8388608, degreeTerms% "12830 1;12834 -1;22916 -1;23803 -1;31349 -1;32900 -1;29203 -2;33440 -2;38911 -2;39514 -2;35998 -1;39943 -1;44314 -1;44400 -1;38455 -1;44823 -1;44905 -1;44976 -1;41558 -2;45171 -2;45407 -2;45470 -2;42922 -1;45736 -1;45925 -1;46009 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12834 B14976.171;22916 B14976.204;23803 B14976.173;31349 B14976.205;32900 B14976.175;29203 B14976.206;33440 B14976.177;38911 B14976.207;39514 B14976.179;29203 B14976.208;33440 B14976.181;38911 B14976.209;39514 B14976.183;35998 B14976.210;39943 B14976.185;44314 B14976.211;44400 B14976.187;38455 B14976.212;44823 B14976.189;44905 B14976.213;44976 B14976.191;41558 B14976.214;45171 B14976.193;45407 B14976.215;45470 B14976.195;41558 B14976.216;45171 B14976.197;45407 B14976.217;45470 B14976.199;42922 B14976.218;45736 B14976.201;45925 B14976.219;46009 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-901615) 33554432, degreeTerms% "12830 1;12833 -1;24348 -1;25480 -1;31349 -1;32900 -1;32698 -2;35352 -2;38911 -2;39514 -2;43921 -1;44050 -1;44314 -1;44400 -1;32897 -1;35513 -1;44905 -1;44976 -1;41243 -2;41673 -2;45407 -2;45470 -2;45800 -1;45853 -1;45925 -1;46009 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12833 B14976.171;24348 B14976.220;25480 B14976.174;31349 B14976.205;32900 B14976.175;32698 B14976.221;35352 B14976.178;38911 B14976.207;39514 B14976.179;32698 B14976.222;35352 B14976.182;38911 B14976.209;39514 B14976.183;43921 B14976.223;44050 B14976.186;44314 B14976.211;44400 B14976.187;32897 B14976.224;35513 B14976.190;44905 B14976.213;44976 B14976.191;41243 B14976.225;41673 B14976.194;45407 B14976.215;45470 B14976.195;41243 B14976.226;41673 B14976.198;45407 B14976.217;45470 B14976.199;45800 B14976.227;45853 B14976.202;45925 B14976.219;46009 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-989871) 33554432, degreeTerms% "12830 1;12832 -1;25899 -1;28599 -1;29203 -1;33440 -1;32698 -1;35352 -1;38911 -1;39514 -1;33151 -1;38395 -1;35998 -1;39943 -1;43921 -1;44050 -1;44314 -1;44400 -1;37306 -1;41015 -1;41558 -1;45171 -1;41243 -1;41673 -1;45407 -1;45470 -1;42083 -1;45635 -1;42922 -1;45736 -1;45800 -1;45853 -1;45925 -1;46009 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12832 B14976.228;25899 B14976.229;28599 B14976.176;29203 B14976.206;33440 B14976.177;32698 B14976.221;35352 B14976.178;38911 B14976.207;39514 B14976.179;33151 B14976.230;38395 B14976.184;35998 B14976.210;39943 B14976.185;43921 B14976.223;44050 B14976.186;44314 B14976.211;44400 B14976.187;37306 B14976.231;41015 B14976.192;41558 B14976.214;45171 B14976.193;41243 B14976.225;41673 B14976.194;45407 B14976.215;45470 B14976.195;42083 B14976.232;45635 B14976.200;42922 B14976.218;45736 B14976.201;45800 B14976.227;45853 B14976.202;45925 B14976.219;46009 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-989871) 33554432, degreeTerms% "12830 1;12832 -1;25899 -1;28599 -1;29203 -1;33440 -1;32698 -1;35352 -1;38911 -1;39514 -1;33151 -1;38395 -1;35998 -1;39943 -1;43921 -1;44050 -1;44314 -1;44400 -1;37306 -1;41015 -1;41558 -1;45171 -1;41243 -1;41673 -1;45407 -1;45470 -1;42083 -1;45635 -1;42922 -1;45736 -1;45800 -1;45853 -1;45925 -1;46009 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-846691) 33554432, degreeTerms% "12830 1;12831 -1;30445 -1;32389 -1;38455 -1;44823 -1;32897 -1;35513 -1;44905 -1;44976 -1;37306 -2;41015 -2;41558 -2;45171 -2;41243 -2;41673 -2;45407 -2;45470 -2;42083 -1;45635 -1;42922 -1;45736 -1;45800 -1;45853 -1;45925 -1;46009 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12831 B14976.171;30445 B14976.233;32389 B14976.188;38455 B14976.212;44823 B14976.189;32897 B14976.224;35513 B14976.190;44905 B14976.213;44976 B14976.191;37306 B14976.231;41015 B14976.192;41558 B14976.214;45171 B14976.193;41243 B14976.225;41673 B14976.194;45407 B14976.215;45470 B14976.195;37306 B14976.234;41015 B14976.196;41558 B14976.216;45171 B14976.197;41243 B14976.226;41673 B14976.198;45407 B14976.217;45470 B14976.199;42083 B14976.232;45635 B14976.200;42922 B14976.218;45736 B14976.201;45800 B14976.227;45853 B14976.202;45925 B14976.219;46009 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1045989) 67108864, degreeTerms% "12836 1;12842 -1;22358 -1;23804 -1;25481 -1;32901 -1;28589 -1;33441 -1;35344 -1;39515 -1;28600 -1;33442 -1;35354 -1;39517 -1;38396 -1;39947 -1;44051 -1;44402 -1;32381 -1;44825 -1;35507 -1;44967 -1;40994 -1;45173 -1;41640 -1;45471 -1;41017 -1;45174 -1;41674 -1;45472 -1;45636 -1;45737 -1;45854 -1;46010 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12842 B14976.171;22358 B14976.172;23804 B14976.173;25481 B14976.174;32901 B14976.175;28589 B14976.176;33441 B14976.177;35344 B14976.178;39515 B14976.179;28600 B14976.180;33442 B14976.181;35354 B14976.182;39517 B14976.183;38396 B14976.184;39947 B14976.185;44051 B14976.186;44402 B14976.187;32381 B14976.188;44825 B14976.189;35507 B14976.190;44967 B14976.191;40994 B14976.192;45173 B14976.193;41640 B14976.194;45471 B14976.195;41017 B14976.196;45174 B14976.197;41674 B14976.198;45472 B14976.199;45636 B14976.200;45737 B14976.201;45854 B14976.202;46010 B14976.203"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-108291) 8388608, degreeTerms% "12836 1;12841 -1;22920 -1;23804 -1;31353 -1;32901 -1;29207 -1;33441 -1;38912 -1;39515 -1;29211 -1;33442 -1;38913 -1;39517 -1;36002 -1;39947 -1;44315 -1;44402 -1;38461 -1;44825 -1;44894 -1;44967 -1;41561 -1;45173 -1;45408 -1;45471 -1;41564 -1;45174 -1;45409 -1;45472 -1;42926 -1;45737 -1;45926 -1;46010 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12841 B14976.171;22920 B14976.204;23804 B14976.173;31353 B14976.205;32901 B14976.175;29207 B14976.206;33441 B14976.177;38912 B14976.207;39515 B14976.179;29211 B14976.208;33442 B14976.181;38913 B14976.209;39517 B14976.183;36002 B14976.210;39947 B14976.185;44315 B14976.211;44402 B14976.187;38461 B14976.212;44825 B14976.189;44894 B14976.213;44967 B14976.191;41561 B14976.214;45173 B14976.193;45408 B14976.235;45471 B14976.195;41564 B14976.216;45174 B14976.197;45409 B14976.217;45472 B14976.199;42926 B14976.218;45737 B14976.201;45926 B14976.219;46010 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-633471) 67108864, degreeTerms% "12836 1;12840 -1;24349 -1;25481 -1;31353 -1;32901 -1;32683 -1;35344 -1;38912 -1;39515 -1;32700 -1;35354 -1;38913 -1;39517 -1;43922 -1;44051 -1;44315 -1;44402 -1;32895 -1;35507 -1;44894 -1;44967 -1;41230 -1;41640 -1;45408 -1;45471 -1;41244 -1;41674 -1;45409 -1;45472 -1;45801 -1;45854 -1;45926 -1;46010 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12840 B14976.171;24349 B14976.220;25481 B14976.174;31353 B14976.205;32901 B14976.175;32683 B14976.221;35344 B14976.178;38912 B14976.207;39515 B14976.179;32700 B14976.222;35354 B14976.182;38913 B14976.209;39517 B14976.183;43922 B14976.223;44051 B14976.186;44315 B14976.211;44402 B14976.187;32895 B14976.224;35507 B14976.190;44894 B14976.213;44967 B14976.191;41230 B14976.225;41640 B14976.194;45408 B14976.235;45471 B14976.195;41244 B14976.226;41674 B14976.198;45409 B14976.217;45472 B14976.199;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-975219) 67108864, degreeTerms% "12836 1;12839 -1;25869 -1;28589 -1;29207 -1;33441 -1;32683 -1;35344 -1;38912 -1;39515 -1;33133 -1;38396 -1;36002 -1;39947 -1;43922 -1;44051 -1;44315 -1;44402 -1;37257 -1;40994 -1;41561 -1;45173 -1;41230 -1;41640 -1;45408 -1;45471 -1;42069 -1;45636 -1;42926 -1;45737 -1;45801 -1;45854 -1;45926 -1;46010 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12839 B14976.171;25869 B14976.229;28589 B14976.176;29207 B14976.206;33441 B14976.177;32683 B14976.221;35344 B14976.178;38912 B14976.207;39515 B14976.179;33133 B14976.230;38396 B14976.184;36002 B14976.210;39947 B14976.185;43922 B14976.223;44051 B14976.186;44315 B14976.211;44402 B14976.187;37257 B14976.231;40994 B14976.192;41561 B14976.214;45173 B14976.193;41230 B14976.225;41640 B14976.194;45408 B14976.235;45471 B14976.195;42069 B14976.232;45636 B14976.200;42926 B14976.218;45737 B14976.201;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-209481) 16777216, degreeTerms% "12836 1;12838 -1;25900 -1;28600 -1;29211 -1;33442 -1;32700 -1;35354 -1;38913 -1;39517 -1;33133 -1;38396 -1;36002 -1;39947 -1;43922 -1;44051 -1;44315 -1;44402 -1;37307 -1;41017 -1;41564 -1;45174 -1;41244 -1;41674 -1;45409 -1;45472 -1;42069 -1;45636 -1;42926 -1;45737 -1;45801 -1;45854 -1;45926 -1;46010 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12838 B14976.171;25900 B14976.236;28600 B14976.180;29211 B14976.208;33442 B14976.181;32700 B14976.222;35354 B14976.182;38913 B14976.209;39517 B14976.183;33133 B14976.230;38396 B14976.184;36002 B14976.210;39947 B14976.185;43922 B14976.223;44051 B14976.186;44315 B14976.211;44402 B14976.187;37307 B14976.234;41017 B14976.196;41564 B14976.216;45174 B14976.197;41244 B14976.226;41674 B14976.198;45409 B14976.217;45472 B14976.199;42069 B14976.232;45636 B14976.200;42926 B14976.218;45737 B14976.201;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-865291) 67108864, degreeTerms% "12836 1;12837 -1;30440 -1;32381 -1;38461 -1;44825 -1;32895 -1;35507 -1;44894 -1;44967 -1;37257 -1;40994 -1;41561 -1;45173 -1;41230 -1;41640 -1;45408 -1;45471 -1;37307 -1;41017 -1;41564 -1;45174 -1;41244 -1;41674 -1;45409 -1;45472 -1;42069 -1;45636 -1;42926 -1;45737 -1;45801 -1;45854 -1;45926 -1;46010 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12837 B14976.171;30440 B14976.233;32381 B14976.188;38461 B14976.212;44825 B14976.189;32895 B14976.224;35507 B14976.190;44894 B14976.213;44967 B14976.191;37257 B14976.231;40994 B14976.192;41561 B14976.214;45173 B14976.193;41230 B14976.225;41640 B14976.194;45408 B14976.235;45471 B14976.195;37307 B14976.234;41017 B14976.196;41564 B14976.216;45174 B14976.197;41244 B14976.226;41674 B14976.198;45409 B14976.217;45472 B14976.199;42069 B14976.232;45636 B14976.200;42926 B14976.218;45737 B14976.201;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-193623) 16777216, degreeTerms% "12843 1;12848 -1;22359 -1;23805 -1;25482 -1;32903 -1;28601 -2;33444 -2;35353 -2;39518 -2;38398 -1;39949 -1;44052 -1;44403 -1;32372 -1;44824 -1;35500 -1;44978 -1;41005 -2;45175 -2;41652 -2;45473 -2;45637 -1;45738 -1;45855 -1;46011 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12848 B14976.171;22359 B14976.172;23805 B14976.173;25482 B14976.174;32903 B14976.175;28601 B14976.176;33444 B14976.177;35353 B14976.178;39518 B14976.179;28601 B14976.180;33444 B14976.181;35353 B14976.182;39518 B14976.183;38398 B14976.184;39949 B14976.185;44052 B14976.186;44403 B14976.187;32372 B14976.188;44824 B14976.189;35500 B14976.190;44978 B14976.191;41005 B14976.192;45175 B14976.193;41652 B14976.194;45473 B14976.195;41005 B14976.196;45175 B14976.197;41652 B14976.198;45473 B14976.199;45637 B14976.200;45738 B14976.201;45855 B14976.202;46011 B14976.203"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (250261) 67108864, degreeTerms% "12843 1;12847 -1;22921 -1;23805 -1;31354 -1;32903 -1;29212 -2;33444 -2;38914 -2;39518 -2;36004 -1;39949 -1;44316 -1;44403 -1;38458 -1;44824 -1;44906 -1;44978 -1;41566 -2;45175 -2;45410 -2;45473 -2;42929 -1;45738 -1;45927 -1;46011 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12847 B14976.171;22921 B14976.204;23805 B14976.173;31354 B14976.205;32903 B14976.175;29212 B14976.206;33444 B14976.177;38914 B14976.207;39518 B14976.179;29212 B14976.208;33444 B14976.181;38914 B14976.209;39518 B14976.183;36004 B14976.210;39949 B14976.185;44316 B14976.211;44403 B14976.187;38458 B14976.212;44824 B14976.189;44906 B14976.213;44978 B14976.191;41566 B14976.214;45175 B14976.193;45410 B14976.215;45473 B14976.195;41566 B14976.216;45175 B14976.197;45410 B14976.217;45473 B14976.199;42929 B14976.218;45738 B14976.201;45927 B14976.219;46011 B14976.203"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-211331) 33554432, degreeTerms% "12843 1;12846 -1;24350 -1;25482 -1;31354 -1;32903 -1;32699 -2;35353 -2;38914 -2;39518 -2;43923 -1;44052 -1;44316 -1;44403 -1;32882 -1;35500 -1;44906 -1;44978 -1;41237 -2;41652 -2;45410 -2;45473 -2;45802 -1;45855 -1;45927 -1;46011 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12846 B14976.171;24350 B14976.220;25482 B14976.174;31354 B14976.205;32903 B14976.175;32699 B14976.221;35353 B14976.178;38914 B14976.207;39518 B14976.179;32699 B14976.222;35353 B14976.182;38914 B14976.209;39518 B14976.183;43923 B14976.223;44052 B14976.186;44316 B14976.211;44403 B14976.187;32882 B14976.224;35500 B14976.190;44906 B14976.213;44978 B14976.191;41237 B14976.225;41652 B14976.194;45410 B14976.215;45473 B14976.195;41237 B14976.226;41652 B14976.198;45410 B14976.217;45473 B14976.199;45802 B14976.227;45855 B14976.202;45927 B14976.219;46011 B14976.203"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (133511) 33554432, degreeTerms% "12843 1;12845 -1;25901 -1;28601 -1;29212 -1;33444 -1;32699 -1;35353 -1;38914 -1;39518 -1;33154 -1;38398 -1;36004 -1;39949 -1;43923 -1;44052 -1;44316 -1;44403 -1;37291 -1;41005 -1;41566 -1;45175 -1;41237 -1;41652 -1;45410 -1;45473 -1;42085 -1;45637 -1;42929 -1;45738 -1;45802 -1;45855 -1;45927 -1;46011 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12845 B14976.228;25901 B14976.229;28601 B14976.176;29212 B14976.206;33444 B14976.177;32699 B14976.221;35353 B14976.178;38914 B14976.207;39518 B14976.179;33154 B14976.230;38398 B14976.184;36004 B14976.210;39949 B14976.185;43923 B14976.223;44052 B14976.186;44316 B14976.211;44403 B14976.187;37291 B14976.231;41005 B14976.192;41566 B14976.214;45175 B14976.193;41237 B14976.225;41652 B14976.194;45410 B14976.215;45473 B14976.195;42085 B14976.232;45637 B14976.200;42929 B14976.218;45738 B14976.201;45802 B14976.227;45855 B14976.202;45927 B14976.219;46011 B14976.203"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (133511) 33554432, degreeTerms% "12843 1;12845 -1;25901 -1;28601 -1;29212 -1;33444 -1;32699 -1;35353 -1;38914 -1;39518 -1;33154 -1;38398 -1;36004 -1;39949 -1;43923 -1;44052 -1;44316 -1;44403 -1;37291 -1;41005 -1;41566 -1;45175 -1;41237 -1;41652 -1;45410 -1;45473 -1;42085 -1;45637 -1;42929 -1;45738 -1;45802 -1;45855 -1;45927 -1;46011 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-420645) 67108864, degreeTerms% "12843 1;12844 -1;30421 -1;32372 -1;38458 -1;44824 -1;32882 -1;35500 -1;44906 -1;44978 -1;37291 -2;41005 -2;41566 -2;45175 -2;41237 -2;41652 -2;45410 -2;45473 -2;42085 -1;45637 -1;42929 -1;45738 -1;45802 -1;45855 -1;45927 -1;46011 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12844 B14976.171;30421 B14976.233;32372 B14976.188;38458 B14976.212;44824 B14976.189;32882 B14976.224;35500 B14976.190;44906 B14976.213;44978 B14976.191;37291 B14976.231;41005 B14976.192;41566 B14976.214;45175 B14976.193;41237 B14976.225;41652 B14976.194;45410 B14976.215;45473 B14976.195;37291 B14976.234;41005 B14976.196;41566 B14976.216;45175 B14976.197;41237 B14976.226;41652 B14976.198;45410 B14976.217;45473 B14976.199;42085 B14976.232;45637 B14976.200;42929 B14976.218;45738 B14976.201;45802 B14976.227;45855 B14976.202;45927 B14976.219;46011 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-353491) 16777216, degreeTerms% "12849 1;12854 -1;22361 -1;23806 -1;25484 -1;32904 -1;28606 -2;33445 -2;35356 -2;39519 -2;38399 -1;39945 -1;44053 -1;44405 -1;32394 -1;44827 -1;35516 -1;44980 -1;41021 -2;45177 -2;41677 -2;45478 -2;45640 -1;45742 -1;45856 -1;46012 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12854 B14976.171;22361 B14976.172;23806 B14976.173;25484 B14976.174;32904 B14976.175;28606 B14976.176;33445 B14976.177;35356 B14976.178;39519 B14976.179;28606 B14976.180;33445 B14976.181;35356 B14976.182;39519 B14976.183;38399 B14976.184;39945 B14976.185;44053 B14976.186;44405 B14976.187;32394 B14976.188;44827 B14976.189;35516 B14976.190;44980 B14976.191;41021 B14976.192;45177 B14976.193;41677 B14976.194;45478 B14976.195;41021 B14976.196;45177 B14976.197;41677 B14976.198;45478 B14976.199;45640 B14976.200;45742 B14976.201;45856 B14976.202;46012 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-842129) 67108864, degreeTerms% "12849 1;12853 -1;22917 -1;23806 -1;31350 -1;32904 -1;29204 -2;33445 -2;38912 -2;39519 -2;36000 -1;39945 -1;44315 -1;44405 -1;38456 -1;44827 -1;44907 -1;44980 -1;41560 -2;45177 -2;45415 -2;45478 -2;42924 -1;45742 -1;45928 -1;46012 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12853 B14976.171;22917 B14976.204;23806 B14976.173;31350 B14976.205;32904 B14976.175;29204 B14976.206;33445 B14976.177;38912 B14976.237;39519 B14976.179;29204 B14976.208;33445 B14976.181;38912 B14976.238;39519 B14976.183;36000 B14976.210;39945 B14976.185;44315 B14976.239;44405 B14976.187;38456 B14976.212;44827 B14976.189;44907 B14976.213;44980 B14976.191;41560 B14976.214;45177 B14976.193;45415 B14976.215;45478 B14976.195;41560 B14976.216;45177 B14976.197;45415 B14976.217;45478 B14976.199;42924 B14976.218;45742 B14976.201;45928 B14976.219;46012 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1785271) 67108864, degreeTerms% "12849 1;12852 -1;24328 -1;25484 -1;31350 -1;32904 -1;32659 -2;35356 -2;38912 -2;39519 -2;43924 -1;44053 -1;44315 -1;44405 -1;32869 -1;35516 -1;44907 -1;44980 -1;41213 -2;41677 -2;45415 -2;45478 -2;45796 -1;45856 -1;45928 -1;46012 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12852 B14976.171;24328 B14976.220;25484 B14976.174;31350 B14976.205;32904 B14976.175;32659 B14976.221;35356 B14976.178;38912 B14976.237;39519 B14976.179;32659 B14976.222;35356 B14976.182;38912 B14976.238;39519 B14976.183;43924 B14976.223;44053 B14976.186;44315 B14976.239;44405 B14976.187;32869 B14976.224;35516 B14976.190;44907 B14976.213;44980 B14976.191;41213 B14976.225;41677 B14976.194;45415 B14976.215;45478 B14976.195;41213 B14976.226;41677 B14976.198;45415 B14976.217;45478 B14976.199;45796 B14976.240;45856 B14976.202;45928 B14976.219;46012 B14976.203"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-732871) 67108864, degreeTerms% "12849 1;12851 -1;25902 -1;28606 -1;29204 -1;33445 -1;32659 -1;35356 -1;38912 -1;39519 -1;33153 -1;38399 -1;36000 -1;39945 -1;43924 -1;44053 -1;44315 -1;44405 -1;37308 -1;41021 -1;41560 -1;45177 -1;41213 -1;41677 -1;45415 -1;45478 -1;42084 -1;45640 -1;42924 -1;45742 -1;45796 -1;45856 -1;45928 -1;46012 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12851 B14976.228;25902 B14976.229;28606 B14976.176;29204 B14976.206;33445 B14976.177;32659 B14976.221;35356 B14976.178;38912 B14976.237;39519 B14976.179;33153 B14976.230;38399 B14976.184;36000 B14976.210;39945 B14976.185;43924 B14976.223;44053 B14976.186;44315 B14976.239;44405 B14976.187;37308 B14976.231;41021 B14976.192;41560 B14976.214;45177 B14976.193;41213 B14976.225;41677 B14976.194;45415 B14976.215;45478 B14976.195;42084 B14976.232;45640 B14976.200;42924 B14976.218;45742 B14976.201;45796 B14976.240;45856 B14976.202;45928 B14976.219;46012 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-732871) 67108864, degreeTerms% "12849 1;12851 -1;25902 -1;28606 -1;29204 -1;33445 -1;32659 -1;35356 -1;38912 -1;39519 -1;33153 -1;38399 -1;36000 -1;39945 -1;43924 -1;44053 -1;44315 -1;44405 -1;37308 -1;41021 -1;41560 -1;45177 -1;41213 -1;41677 -1;45415 -1;45478 -1;42084 -1;45640 -1;42924 -1;45742 -1;45796 -1;45856 -1;45928 -1;46012 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1591961) 67108864, degreeTerms% "12849 1;12850 -1;30447 -1;32394 -1;38456 -1;44827 -1;32869 -1;35516 -1;44907 -1;44980 -1;37308 -2;41021 -2;41560 -2;45177 -2;41213 -2;41677 -2;45415 -2;45478 -2;42084 -1;45640 -1;42924 -1;45742 -1;45796 -1;45856 -1;45928 -1;46012 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12850 B14976.171;30447 B14976.233;32394 B14976.188;38456 B14976.212;44827 B14976.189;32869 B14976.224;35516 B14976.190;44907 B14976.213;44980 B14976.191;37308 B14976.231;41021 B14976.192;41560 B14976.214;45177 B14976.193;41213 B14976.225;41677 B14976.194;45415 B14976.215;45478 B14976.195;37308 B14976.234;41021 B14976.196;41560 B14976.216;45177 B14976.197;41213 B14976.226;41677 B14976.198;45415 B14976.217;45478 B14976.199;42084 B14976.232;45640 B14976.200;42924 B14976.218;45742 B14976.201;45796 B14976.240;45856 B14976.202;45928 B14976.219;46012 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows15120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1834233) 67108864, degreeTerms% "12855 1;12860 -1;22362 -1;23807 -1;25487 -1;32906 -1;28607 -2;33447 -2;35359 -2;39521 -2;38400 -1;39946 -1;44054 -1;44406 -1;32391 -1;44826 -1;35518 -1;44984 -1;41023 -2;45178 -2;41682 -2;45479 -2;45641 -1;45743 -1;45857 -1;46013 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12860 B14976.171;22362 B14976.172;23807 B14976.173;25487 B14976.174;32906 B14976.175;28607 B14976.176;33447 B14976.177;35359 B14976.178;39521 B14976.179;28607 B14976.180;33447 B14976.181;35359 B14976.182;39521 B14976.183;38400 B14976.184;39946 B14976.185;44054 B14976.186;44406 B14976.187;32391 B14976.188;44826 B14976.189;35518 B14976.190;44984 B14976.191;41023 B14976.192;45178 B14976.193;41682 B14976.194;45479 B14976.195;41023 B14976.196;45178 B14976.197;41682 B14976.198;45479 B14976.199;45641 B14976.200;45743 B14976.201;45857 B14976.202;46013 B14976.203"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-349085) 33554432, degreeTerms% "12855 1;12859 -1;22918 -1;23807 -1;31352 -1;32906 -1;29205 -2;33447 -2;38914 -2;39521 -2;35999 -1;39946 -1;44316 -1;44406 -1;38447 -1;44826 -1;44911 -1;44984 -1;41547 -2;45178 -2;45416 -2;45479 -2;42916 -1;45743 -1;45929 -1;46013 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12859 B14976.171;22918 B14976.204;23807 B14976.173;31352 B14976.205;32906 B14976.175;29205 B14976.206;33447 B14976.177;38914 B14976.237;39521 B14976.179;29205 B14976.208;33447 B14976.181;38914 B14976.238;39521 B14976.183;35999 B14976.210;39946 B14976.185;44316 B14976.239;44406 B14976.187;38447 B14976.212;44826 B14976.189;44911 B14976.213;44984 B14976.191;41547 B14976.214;45178 B14976.193;45416 B14976.215;45479 B14976.195;41547 B14976.216;45178 B14976.197;45416 B14976.217;45479 B14976.199;42916 B14976.218;45743 B14976.201;45929 B14976.219;46013 B14976.203"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-697235) 67108864, degreeTerms% "12855 1;12858 -1;24351 -1;25487 -1;31352 -1;32906 -1;32701 -2;35359 -2;38914 -2;39521 -2;43925 -1;44054 -1;44316 -1;44406 -1;32887 -1;35518 -1;44911 -1;44984 -1;41248 -2;41682 -2;45416 -2;45479 -2;45803 -1;45857 -1;45929 -1;46013 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12858 B14976.171;24351 B14976.220;25487 B14976.174;31352 B14976.205;32906 B14976.175;32701 B14976.221;35359 B14976.178;38914 B14976.237;39521 B14976.179;32701 B14976.222;35359 B14976.182;38914 B14976.238;39521 B14976.183;43925 B14976.223;44054 B14976.186;44316 B14976.239;44406 B14976.187;32887 B14976.224;35518 B14976.190;44911 B14976.213;44984 B14976.191;41248 B14976.225;41682 B14976.194;45416 B14976.215;45479 B14976.195;41248 B14976.226;41682 B14976.198;45416 B14976.217;45479 B14976.199;45803 B14976.227;45857 B14976.202;45929 B14976.219;46013 B14976.203"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-148995) 16777216, degreeTerms% "12855 1;12857 -1;25903 -1;28607 -1;29205 -1;33447 -1;32701 -1;35359 -1;38914 -1;39521 -1;33152 -1;38400 -1;35999 -1;39946 -1;43925 -1;44054 -1;44316 -1;44406 -1;37297 -1;41023 -1;41547 -1;45178 -1;41248 -1;41682 -1;45416 -1;45479 -1;42081 -1;45641 -1;42916 -1;45743 -1;45803 -1;45857 -1;45929 -1;46013 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12857 B14976.228;25903 B14976.229;28607 B14976.176;29205 B14976.206;33447 B14976.177;32701 B14976.221;35359 B14976.178;38914 B14976.237;39521 B14976.179;33152 B14976.230;38400 B14976.184;35999 B14976.210;39946 B14976.185;43925 B14976.223;44054 B14976.186;44316 B14976.239;44406 B14976.187;37297 B14976.231;41023 B14976.192;41547 B14976.214;45178 B14976.193;41248 B14976.225;41682 B14976.194;45416 B14976.215;45479 B14976.195;42081 B14976.232;45641 B14976.200;42916 B14976.218;45743 B14976.201;45803 B14976.227;45857 B14976.202;45929 B14976.219;46013 B14976.203"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-148995) 16777216, degreeTerms% "12855 1;12857 -1;25903 -1;28607 -1;29205 -1;33447 -1;32701 -1;35359 -1;38914 -1;39521 -1;33152 -1;38400 -1;35999 -1;39946 -1;43925 -1;44054 -1;44316 -1;44406 -1;37297 -1;41023 -1;41547 -1;45178 -1;41248 -1;41682 -1;45416 -1;45479 -1;42081 -1;45641 -1;42916 -1;45743 -1;45803 -1;45857 -1;45929 -1;46013 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-330189) 16777216, degreeTerms% "12855 1;12856 -1;30428 -1;32391 -1;38447 -1;44826 -1;32887 -1;35518 -1;44911 -1;44984 -1;37297 -2;41023 -2;41547 -2;45178 -2;41248 -2;41682 -2;45416 -2;45479 -2;42081 -1;45641 -1;42916 -1;45743 -1;45803 -1;45857 -1;45929 -1;46013 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12856 B14976.171;30428 B14976.233;32391 B14976.188;38447 B14976.212;44826 B14976.189;32887 B14976.224;35518 B14976.190;44911 B14976.213;44984 B14976.191;37297 B14976.231;41023 B14976.192;41547 B14976.214;45178 B14976.193;41248 B14976.225;41682 B14976.194;45416 B14976.215;45479 B14976.195;37297 B14976.234;41023 B14976.196;41547 B14976.216;45178 B14976.197;41248 B14976.226;41682 B14976.198;45416 B14976.217;45479 B14976.199;42081 B14976.232;45641 B14976.200;42916 B14976.218;45743 B14976.201;45803 B14976.227;45857 B14976.202;45929 B14976.219;46013 B14976.203"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-290463) 67108864, degreeTerms% "12861 1;12867 -1;22363 -1;23808 -1;25485 -1;32907 -1;28603 -1;33448 -1;35355 -1;39522 -1;28608 -1;33451 -1;35357 -1;39524 -1;38402 -1;39952 -1;44055 -1;44409 -1;32393 -1;44829 -1;35515 -1;44979 -1;41018 -1;45181 -1;41675 -1;45480 -1;41022 -1;45183 -1;41678 -1;45481 -1;45642 -1;45744 -1;45858 -1;46014 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12867 B14976.171;22363 B14976.172;23808 B14976.173;25485 B14976.174;32907 B14976.175;28603 B14976.176;33448 B14976.177;35355 B14976.178;39522 B14976.179;28608 B14976.180;33451 B14976.181;35357 B14976.182;39524 B14976.183;38402 B14976.184;39952 B14976.185;44055 B14976.186;44409 B14976.187;32393 B14976.188;44829 B14976.189;35515 B14976.190;44979 B14976.191;41018 B14976.192;45181 B14976.193;41675 B14976.194;45480 B14976.195;41022 B14976.196;45183 B14976.197;41678 B14976.198;45481 B14976.199;45642 B14976.200;45744 B14976.201;45858 B14976.202;46014 B14976.203"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (66385) 67108864, degreeTerms% "12861 1;12866 -1;22923 -1;23808 -1;31355 -1;32907 -1;29209 -1;33448 -1;38915 -1;39522 -1;29213 -1;33451 -1;38917 -1;39524 -1;36003 -1;39952 -1;44318 -1;44409 -1;38462 -1;44829 -1;44898 -1;44979 -1;41563 -1;45181 -1;45417 -1;45480 -1;41565 -1;45183 -1;45418 -1;45481 -1;42928 -1;45744 -1;45930 -1;46014 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12866 B14976.171;22923 B14976.204;23808 B14976.173;31355 B14976.205;32907 B14976.175;29209 B14976.206;33448 B14976.177;38915 B14976.207;39522 B14976.179;29213 B14976.208;33451 B14976.181;38917 B14976.209;39524 B14976.183;36003 B14976.210;39952 B14976.185;44318 B14976.211;44409 B14976.187;38462 B14976.212;44829 B14976.189;44898 B14976.241;44979 B14976.191;41563 B14976.214;45181 B14976.193;45417 B14976.215;45480 B14976.195;41565 B14976.216;45183 B14976.197;45418 B14976.217;45481 B14976.199;42928 B14976.218;45744 B14976.201;45930 B14976.219;46014 B14976.203"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-364337) 16777216, degreeTerms% "12861 1;12865 -1;24336 -1;25485 -1;31355 -1;32907 -1;32649 -1;35355 -1;38915 -1;39522 -1;32668 -1;35357 -1;38917 -1;39524 -1;43926 -1;44055 -1;44318 -1;44409 -1;32861 -1;35515 -1;44898 -1;44979 -1;41192 -1;41675 -1;45417 -1;45480 -1;41222 -1;41678 -1;45418 -1;45481 -1;45787 -1;45858 -1;45930 -1;46014 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12865 B14976.171;24336 B14976.220;25485 B14976.174;31355 B14976.205;32907 B14976.175;32649 B14976.221;35355 B14976.178;38915 B14976.207;39522 B14976.179;32668 B14976.222;35357 B14976.182;38917 B14976.209;39524 B14976.183;43926 B14976.223;44055 B14976.186;44318 B14976.211;44409 B14976.187;32861 B14976.224;35515 B14976.190;44898 B14976.241;44979 B14976.191;41192 B14976.225;41675 B14976.194;45417 B14976.215;45480 B14976.195;41222 B14976.226;41678 B14976.198;45418 B14976.217;45481 B14976.199;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1026859) 67108864, degreeTerms% "12861 1;12864 -1;25878 -1;28603 -1;29209 -1;33448 -1;32649 -1;35355 -1;38915 -1;39522 -1;33141 -1;38402 -1;36003 -1;39952 -1;43926 -1;44055 -1;44318 -1;44409 -1;37267 -1;41018 -1;41563 -1;45181 -1;41192 -1;41675 -1;45417 -1;45480 -1;42078 -1;45642 -1;42928 -1;45744 -1;45787 -1;45858 -1;45930 -1;46014 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12864 B14976.171;25878 B14976.229;28603 B14976.176;29209 B14976.206;33448 B14976.177;32649 B14976.221;35355 B14976.178;38915 B14976.207;39522 B14976.179;33141 B14976.230;38402 B14976.184;36003 B14976.210;39952 B14976.185;43926 B14976.223;44055 B14976.186;44318 B14976.211;44409 B14976.187;37267 B14976.231;41018 B14976.192;41563 B14976.214;45181 B14976.193;41192 B14976.225;41675 B14976.194;45417 B14976.215;45480 B14976.195;42078 B14976.242;45642 B14976.200;42928 B14976.218;45744 B14976.201;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1476995) 67108864, degreeTerms% "12861 1;12863 -1;25904 -1;28608 -1;29213 -1;33451 -1;32668 -1;35357 -1;38917 -1;39524 -1;33141 -1;38402 -1;36003 -1;39952 -1;43926 -1;44055 -1;44318 -1;44409 -1;37309 -1;41022 -1;41565 -1;45183 -1;41222 -1;41678 -1;45418 -1;45481 -1;42078 -1;45642 -1;42928 -1;45744 -1;45787 -1;45858 -1;45930 -1;46014 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12863 B14976.171;25904 B14976.236;28608 B14976.180;29213 B14976.208;33451 B14976.181;32668 B14976.222;35357 B14976.182;38917 B14976.209;39524 B14976.183;33141 B14976.230;38402 B14976.184;36003 B14976.210;39952 B14976.185;43926 B14976.223;44055 B14976.186;44318 B14976.211;44409 B14976.187;37309 B14976.234;41022 B14976.196;41565 B14976.216;45183 B14976.197;41222 B14976.226;41678 B14976.198;45418 B14976.217;45481 B14976.199;42078 B14976.242;45642 B14976.200;42928 B14976.218;45744 B14976.201;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-258187) 16777216, degreeTerms% "12861 1;12862 -1;30446 -1;32393 -1;38462 -1;44829 -1;32861 -1;35515 -1;44898 -1;44979 -1;37267 -1;41018 -1;41563 -1;45181 -1;41192 -1;41675 -1;45417 -1;45480 -1;37309 -1;41022 -1;41565 -1;45183 -1;41222 -1;41678 -1;45418 -1;45481 -1;42078 -1;45642 -1;42928 -1;45744 -1;45787 -1;45858 -1;45930 -1;46014 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12862 B14976.171;30446 B14976.233;32393 B14976.188;38462 B14976.212;44829 B14976.189;32861 B14976.224;35515 B14976.190;44898 B14976.241;44979 B14976.191;37267 B14976.231;41018 B14976.192;41563 B14976.214;45181 B14976.193;41192 B14976.225;41675 B14976.194;45417 B14976.215;45480 B14976.195;37309 B14976.234;41022 B14976.196;41565 B14976.216;45183 B14976.197;41222 B14976.226;41678 B14976.198;45418 B14976.217;45481 B14976.199;42078 B14976.242;45642 B14976.200;42928 B14976.218;45744 B14976.201;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-766571) 67108864, degreeTerms% "12868 1;12873 -1;22364 -1;23809 -1;25488 -1;32909 -1;28604 -2;33449 -2;35358 -2;39526 -2;38401 -1;39950 -1;44056 -1;44410 -1;32395 -1;44830 -1;35520 -1;44982 -1;41020 -2;45182 -2;41680 -2;45482 -2;45643 -1;45745 -1;45859 -1;46015 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12873 B14976.171;22364 B14976.172;23809 B14976.173;25488 B14976.174;32909 B14976.175;28604 B14976.176;33449 B14976.177;35358 B14976.178;39526 B14976.179;28604 B14976.180;33449 B14976.181;35358 B14976.182;39526 B14976.183;38401 B14976.184;39950 B14976.185;44056 B14976.186;44410 B14976.187;32395 B14976.188;44830 B14976.189;35520 B14976.190;44982 B14976.191;41020 B14976.192;45182 B14976.193;41680 B14976.194;45482 B14976.195;41020 B14976.196;45182 B14976.197;41680 B14976.198;45482 B14976.199;45643 B14976.200;45745 B14976.201;45859 B14976.202;46015 B14976.203"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-357373) 67108864, degreeTerms% "12868 1;12872 -1;22922 -1;23809 -1;31357 -1;32909 -1;29208 -2;33449 -2;38916 -2;39526 -2;36001 -1;39950 -1;44317 -1;44410 -1;38460 -1;44830 -1;44909 -1;44982 -1;41551 -2;45182 -2;45419 -2;45482 -2;42925 -1;45745 -1;45931 -1;46015 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12872 B14976.171;22922 B14976.204;23809 B14976.173;31357 B14976.205;32909 B14976.175;29208 B14976.206;33449 B14976.177;38916 B14976.237;39526 B14976.179;29208 B14976.208;33449 B14976.181;38916 B14976.238;39526 B14976.183;36001 B14976.210;39950 B14976.185;44317 B14976.239;44410 B14976.187;38460 B14976.212;44830 B14976.189;44909 B14976.213;44982 B14976.191;41551 B14976.243;45182 B14976.193;45419 B14976.215;45482 B14976.195;41551 B14976.244;45182 B14976.197;45419 B14976.217;45482 B14976.199;42925 B14976.218;45745 B14976.201;45931 B14976.219;46015 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-24295) 8388608, degreeTerms% "12868 1;12871 -1;24352 -1;25488 -1;31357 -1;32909 -1;32689 -2;35358 -2;38916 -2;39526 -2;43928 -1;44056 -1;44317 -1;44410 -1;32898 -1;35520 -1;44909 -1;44982 -1;41246 -2;41680 -2;45419 -2;45482 -2;45804 -1;45859 -1;45931 -1;46015 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12871 B14976.171;24352 B14976.220;25488 B14976.174;31357 B14976.205;32909 B14976.175;32689 B14976.221;35358 B14976.178;38916 B14976.237;39526 B14976.179;32689 B14976.222;35358 B14976.182;38916 B14976.238;39526 B14976.183;43928 B14976.223;44056 B14976.186;44317 B14976.239;44410 B14976.187;32898 B14976.224;35520 B14976.190;44909 B14976.213;44982 B14976.191;41246 B14976.225;41680 B14976.194;45419 B14976.215;45482 B14976.195;41246 B14976.226;41680 B14976.198;45419 B14976.217;45482 B14976.199;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (65507) 33554432, degreeTerms% "12868 1;12870 -1;25886 -1;28604 -1;29208 -1;33449 -1;32689 -1;35358 -1;38916 -1;39526 -1;33123 -1;38401 -1;36001 -1;39950 -1;43928 -1;44056 -1;44317 -1;44410 -1;37276 -1;41020 -1;41551 -1;45182 -1;41246 -1;41680 -1;45419 -1;45482 -1;42062 -1;45643 -1;42925 -1;45745 -1;45804 -1;45859 -1;45931 -1;46015 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12870 B14976.228;25886 B14976.229;28604 B14976.176;29208 B14976.206;33449 B14976.177;32689 B14976.221;35358 B14976.178;38916 B14976.237;39526 B14976.179;33123 B14976.230;38401 B14976.184;36001 B14976.210;39950 B14976.185;43928 B14976.223;44056 B14976.186;44317 B14976.239;44410 B14976.187;37276 B14976.231;41020 B14976.192;41551 B14976.243;45182 B14976.193;41246 B14976.225;41680 B14976.194;45419 B14976.215;45482 B14976.195;42062 B14976.232;45643 B14976.200;42925 B14976.218;45745 B14976.201;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (65507) 33554432, degreeTerms% "12868 1;12870 -1;25886 -1;28604 -1;29208 -1;33449 -1;32689 -1;35358 -1;38916 -1;39526 -1;33123 -1;38401 -1;36001 -1;39950 -1;43928 -1;44056 -1;44317 -1;44410 -1;37276 -1;41020 -1;41551 -1;45182 -1;41246 -1;41680 -1;45419 -1;45482 -1;42062 -1;45643 -1;42925 -1;45745 -1;45804 -1;45859 -1;45931 -1;46015 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12870 B14976.228;25886 B14976.229;28604 B14976.176;29208 B14976.206;33449 B14976.177;32689 B14976.221;35358 B14976.178;38916 B14976.237;39526 B14976.179;33123 B14976.230;38401 B14976.184;36001 B14976.210;39950 B14976.185;43928 B14976.223;44056 B14976.186;44317 B14976.239;44410 B14976.187;37276 B14976.231;41020 B14976.192;41551 B14976.243;45182 B14976.193;41246 B14976.225;41680 B14976.194;45419 B14976.215;45482 B14976.195;42062 B14976.232;45643 B14976.200;42925 B14976.218;45745 B14976.201;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (331289) 67108864, degreeTerms% "12868 1;12869 -1;30448 -1;32395 -1;38460 -1;44830 -1;32898 -1;35520 -1;44909 -1;44982 -1;37276 -2;41020 -2;41551 -2;45182 -2;41246 -2;41680 -2;45419 -2;45482 -2;42062 -1;45643 -1;42925 -1;45745 -1;45804 -1;45859 -1;45931 -1;46015 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12869 B14976.171;30448 B14976.233;32395 B14976.188;38460 B14976.212;44830 B14976.189;32898 B14976.224;35520 B14976.190;44909 B14976.213;44982 B14976.191;37276 B14976.231;41020 B14976.192;41551 B14976.243;45182 B14976.193;41246 B14976.225;41680 B14976.194;45419 B14976.215;45482 B14976.195;37276 B14976.234;41020 B14976.196;41551 B14976.244;45182 B14976.197;41246 B14976.226;41680 B14976.198;45419 B14976.217;45482 B14976.199;42062 B14976.232;45643 B14976.200;42925 B14976.218;45745 B14976.201;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1407981) 67108864, degreeTerms% "12874 1;12880 -1;22365 -1;23810 -1;25489 -1;32910 -1;28588 -1;33452 -1;35343 -1;39527 -1;28609 -1;33463 -1;35367 -1;39550 -1;38404 -1;39977 -1;44057 -1;44421 -1;32379 -1;44840 -1;35505 -1;44966 -1;40992 -1;45196 -1;41637 -1;45483 -1;41034 -1;45207 -1;41683 -1;45495 -1;45644 -1;45746 -1;45860 -1;46016 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12880 B14976.171;22365 B14976.172;23810 B14976.173;25489 B14976.174;32910 B14976.175;28588 B14976.176;33452 B14976.177;35343 B14976.178;39527 B14976.179;28609 B14976.180;33463 B14976.181;35367 B14976.182;39550 B14976.183;38404 B14976.184;39977 B14976.185;44057 B14976.186;44421 B14976.187;32379 B14976.188;44840 B14976.189;35505 B14976.190;44966 B14976.191;40992 B14976.192;45196 B14976.193;41637 B14976.194;45483 B14976.195;41034 B14976.196;45207 B14976.197;41683 B14976.198;45495 B14976.199;45644 B14976.200;45746 B14976.201;45860 B14976.202;46016 B14976.203"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2540545) 67108864, degreeTerms% "12874 1;12879 -1;22942 -1;23810 -1;31365 -1;32910 -1;29241 -1;33452 -1;38918 -1;39527 -1;29263 -1;33463 -1;38929 -1;39550 -1;36022 -1;39977 -1;44319 -1;44421 -1;38488 -1;44840 -1;44893 -1;44966 -1;41558 -1;45196 -1;45407 -1;45483 -1;41582 -1;45207 -1;45420 -1;45495 -1;42940 -1;45746 -1;45932 -1;46016 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12879 B14976.171;22942 B14976.204;23810 B14976.173;31365 B14976.205;32910 B14976.175;29241 B14976.206;33452 B14976.177;38918 B14976.207;39527 B14976.179;29263 B14976.208;33463 B14976.181;38929 B14976.209;39550 B14976.183;36022 B14976.210;39977 B14976.185;44319 B14976.211;44421 B14976.187;38488 B14976.212;44840 B14976.189;44893 B14976.213;44966 B14976.191;41558 B14976.243;45196 B14976.193;45407 B14976.235;45483 B14976.195;41582 B14976.216;45207 B14976.197;45420 B14976.217;45495 B14976.199;42940 B14976.218;45746 B14976.201;45932 B14976.219;46016 B14976.203"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-812461) 33554432, degreeTerms% "12874 1;12878 -1;24353 -1;25489 -1;31365 -1;32910 -1;32680 -1;35343 -1;38918 -1;39527 -1;32705 -1;35367 -1;38929 -1;39550 -1;43930 -1;44057 -1;44319 -1;44421 -1;32893 -1;35505 -1;44893 -1;44966 -1;41228 -1;41637 -1;45407 -1;45483 -1;41249 -1;41683 -1;45420 -1;45495 -1;45805 -1;45860 -1;45932 -1;46016 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12878 B14976.171;24353 B14976.220;25489 B14976.174;31365 B14976.205;32910 B14976.175;32680 B14976.221;35343 B14976.178;38918 B14976.207;39527 B14976.179;32705 B14976.222;35367 B14976.182;38929 B14976.209;39550 B14976.183;43930 B14976.223;44057 B14976.186;44319 B14976.211;44421 B14976.187;32893 B14976.224;35505 B14976.190;44893 B14976.213;44966 B14976.191;41228 B14976.225;41637 B14976.194;45407 B14976.235;45483 B14976.195;41249 B14976.226;41683 B14976.198;45420 B14976.217;45495 B14976.199;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-448823) 16777216, degreeTerms% "12874 1;12877 -1;25865 -1;28588 -1;29241 -1;33452 -1;32680 -1;35343 -1;38918 -1;39527 -1;33127 -1;38404 -1;36022 -1;39977 -1;43930 -1;44057 -1;44319 -1;44421 -1;37250 -1;40992 -1;41558 -1;45196 -1;41228 -1;41637 -1;45407 -1;45483 -1;42064 -1;45644 -1;42940 -1;45746 -1;45805 -1;45860 -1;45932 -1;46016 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12877 B14976.171;25865 B14976.229;28588 B14976.176;29241 B14976.206;33452 B14976.177;32680 B14976.221;35343 B14976.178;38918 B14976.207;39527 B14976.179;33127 B14976.230;38404 B14976.184;36022 B14976.210;39977 B14976.185;43930 B14976.223;44057 B14976.186;44319 B14976.211;44421 B14976.187;37250 B14976.231;40992 B14976.192;41558 B14976.243;45196 B14976.193;41228 B14976.225;41637 B14976.194;45407 B14976.235;45483 B14976.195;42064 B14976.232;45644 B14976.200;42940 B14976.218;45746 B14976.201;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1444909) 67108864, degreeTerms% "12874 1;12876 -1;25905 -1;28609 -1;29263 -1;33463 -1;32705 -1;35367 -1;38929 -1;39550 -1;33127 -1;38404 -1;36022 -1;39977 -1;43930 -1;44057 -1;44319 -1;44421 -1;37310 -1;41034 -1;41582 -1;45207 -1;41249 -1;41683 -1;45420 -1;45495 -1;42064 -1;45644 -1;42940 -1;45746 -1;45805 -1;45860 -1;45932 -1;46016 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12876 B14976.171;25905 B14976.236;28609 B14976.180;29263 B14976.208;33463 B14976.181;32705 B14976.222;35367 B14976.182;38929 B14976.209;39550 B14976.183;33127 B14976.230;38404 B14976.184;36022 B14976.210;39977 B14976.185;43930 B14976.223;44057 B14976.186;44319 B14976.211;44421 B14976.187;37310 B14976.234;41034 B14976.196;41582 B14976.216;45207 B14976.197;41249 B14976.226;41683 B14976.198;45420 B14976.217;45495 B14976.199;42064 B14976.232;45644 B14976.200;42940 B14976.218;45746 B14976.201;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-888365) 67108864, degreeTerms% "12874 1;12875 -1;30438 -1;32379 -1;38488 -1;44840 -1;32893 -1;35505 -1;44893 -1;44966 -1;37250 -1;40992 -1;41558 -1;45196 -1;41228 -1;41637 -1;45407 -1;45483 -1;37310 -1;41034 -1;41582 -1;45207 -1;41249 -1;41683 -1;45420 -1;45495 -1;42064 -1;45644 -1;42940 -1;45746 -1;45805 -1;45860 -1;45932 -1;46016 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12875 B14976.171;30438 B14976.233;32379 B14976.188;38488 B14976.212;44840 B14976.189;32893 B14976.224;35505 B14976.190;44893 B14976.213;44966 B14976.191;37250 B14976.231;40992 B14976.192;41558 B14976.243;45196 B14976.193;41228 B14976.225;41637 B14976.194;45407 B14976.235;45483 B14976.195;37310 B14976.234;41034 B14976.196;41582 B14976.216;45207 B14976.197;41249 B14976.226;41683 B14976.198;45420 B14976.217;45495 B14976.199;42064 B14976.232;45644 B14976.200;42940 B14976.218;45746 B14976.201;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2508841) 67108864, degreeTerms% "12881 1;12886 -1;22366 -1;23811 -1;25490 -1;32911 -1;28590 -2;33453 -2;35346 -2;39529 -2;38405 -1;39978 -1;44058 -1;44422 -1;32380 -1;44841 -1;35506 -1;44969 -1;40996 -2;45197 -2;41641 -2;45484 -2;45645 -1;45747 -1;45861 -1;46017 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12886 B14976.171;22366 B14976.172;23811 B14976.173;25490 B14976.174;32911 B14976.175;28590 B14976.176;33453 B14976.177;35346 B14976.178;39529 B14976.179;28590 B14976.180;33453 B14976.181;35346 B14976.182;39529 B14976.183;38405 B14976.184;39978 B14976.185;44058 B14976.186;44422 B14976.187;32380 B14976.188;44841 B14976.189;35506 B14976.190;44969 B14976.191;40996 B14976.192;45197 B14976.193;41641 B14976.194;45484 B14976.195;40996 B14976.196;45197 B14976.197;41641 B14976.198;45484 B14976.199;45645 B14976.200;45747 B14976.201;45861 B14976.202;46017 B14976.203"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1083247) 16777216, degreeTerms% "12881 1;12885 -1;22943 -1;23811 -1;31366 -1;32911 -1;29245 -2;33453 -2;38919 -2;39529 -2;36024 -1;39978 -1;44320 -1;44422 -1;38490 -1;44841 -1;44896 -1;44969 -1;41566 -2;45197 -2;45410 -2;45484 -2;42943 -1;45747 -1;45933 -1;46017 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12885 B14976.171;22943 B14976.204;23811 B14976.173;31366 B14976.205;32911 B14976.175;29245 B14976.206;33453 B14976.177;38919 B14976.207;39529 B14976.179;29245 B14976.208;33453 B14976.181;38919 B14976.209;39529 B14976.183;36024 B14976.210;39978 B14976.185;44320 B14976.211;44422 B14976.187;38490 B14976.212;44841 B14976.189;44896 B14976.213;44969 B14976.191;41566 B14976.243;45197 B14976.193;45410 B14976.235;45484 B14976.195;41566 B14976.244;45197 B14976.197;45410 B14976.245;45484 B14976.199;42943 B14976.218;45747 B14976.201;45933 B14976.219;46017 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-357625) 8388608, degreeTerms% "12881 1;12884 -1;24354 -1;25490 -1;31366 -1;32911 -1;32685 -2;35346 -2;38919 -2;39529 -2;43931 -1;44058 -1;44320 -1;44422 -1;32894 -1;35506 -1;44896 -1;44969 -1;41231 -2;41641 -2;45410 -2;45484 -2;45806 -1;45861 -1;45933 -1;46017 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12884 B14976.171;24354 B14976.220;25490 B14976.174;31366 B14976.205;32911 B14976.175;32685 B14976.221;35346 B14976.178;38919 B14976.207;39529 B14976.179;32685 B14976.222;35346 B14976.182;38919 B14976.209;39529 B14976.183;43931 B14976.223;44058 B14976.186;44320 B14976.211;44422 B14976.187;32894 B14976.224;35506 B14976.190;44896 B14976.213;44969 B14976.191;41231 B14976.225;41641 B14976.194;45410 B14976.235;45484 B14976.195;41231 B14976.226;41641 B14976.198;45410 B14976.245;45484 B14976.199;45806 B14976.227;45861 B14976.202;45933 B14976.219;46017 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-885729) 33554432, degreeTerms% "12881 1;12883 -1;25870 -1;28590 -1;29245 -1;33453 -1;32685 -1;35346 -1;38919 -1;39529 -1;33130 -1;38405 -1;36024 -1;39978 -1;43931 -1;44058 -1;44320 -1;44422 -1;37258 -1;40996 -1;41566 -1;45197 -1;41231 -1;41641 -1;45410 -1;45484 -1;42066 -1;45645 -1;42943 -1;45747 -1;45806 -1;45861 -1;45933 -1;46017 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12883 B14976.228;25870 B14976.229;28590 B14976.176;29245 B14976.206;33453 B14976.177;32685 B14976.221;35346 B14976.178;38919 B14976.207;39529 B14976.179;33130 B14976.230;38405 B14976.184;36024 B14976.210;39978 B14976.185;43931 B14976.223;44058 B14976.186;44320 B14976.211;44422 B14976.187;37258 B14976.231;40996 B14976.192;41566 B14976.243;45197 B14976.193;41231 B14976.225;41641 B14976.194;45410 B14976.235;45484 B14976.195;42066 B14976.232;45645 B14976.200;42943 B14976.218;45747 B14976.201;45806 B14976.227;45861 B14976.202;45933 B14976.219;46017 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-885729) 33554432, degreeTerms% "12881 1;12883 -1;25870 -1;28590 -1;29245 -1;33453 -1;32685 -1;35346 -1;38919 -1;39529 -1;33130 -1;38405 -1;36024 -1;39978 -1;43931 -1;44058 -1;44320 -1;44422 -1;37258 -1;40996 -1;41566 -1;45197 -1;41231 -1;41641 -1;45410 -1;45484 -1;42066 -1;45645 -1;42943 -1;45747 -1;45806 -1;45861 -1;45933 -1;46017 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1297379) 33554432, degreeTerms% "12881 1;12882 -1;30439 -1;32380 -1;38490 -1;44841 -1;32894 -1;35506 -1;44896 -1;44969 -1;37258 -2;40996 -2;41566 -2;45197 -2;41231 -2;41641 -2;45410 -2;45484 -2;42066 -1;45645 -1;42943 -1;45747 -1;45806 -1;45861 -1;45933 -1;46017 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12882 B14976.171;30439 B14976.233;32380 B14976.188;38490 B14976.212;44841 B14976.189;32894 B14976.224;35506 B14976.190;44896 B14976.213;44969 B14976.191;37258 B14976.231;40996 B14976.192;41566 B14976.243;45197 B14976.193;41231 B14976.225;41641 B14976.194;45410 B14976.235;45484 B14976.195;37258 B14976.234;40996 B14976.196;41566 B14976.244;45197 B14976.197;41231 B14976.226;41641 B14976.198;45410 B14976.245;45484 B14976.199;42066 B14976.232;45645 B14976.200;42943 B14976.218;45747 B14976.201;45806 B14976.227;45861 B14976.202;45933 B14976.219;46017 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (188989) 67108864, degreeTerms% "12887 1;12893 -1;22367 -1;23812 -1;25491 -1;32913 -1;28591 -1;33455 -1;35345 -1;39530 -1;28610 -1;33465 -1;35361 -1;39551 -1;38407 -1;39980 -1;44059 -1;44423 -1;32371 -1;44832 -1;35499 -1;44968 -1;40993 -1;45198 -1;41638 -1;45485 -1;41007 -1;45208 -1;41653 -1;45496 -1;45646 -1;45748 -1;45862 -1;46018 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12893 B14976.171;22367 B14976.172;23812 B14976.173;25491 B14976.174;32913 B14976.175;28591 B14976.176;33455 B14976.177;35345 B14976.178;39530 B14976.179;28610 B14976.180;33465 B14976.181;35361 B14976.182;39551 B14976.183;38407 B14976.184;39980 B14976.185;44059 B14976.186;44423 B14976.187;32371 B14976.188;44832 B14976.189;35499 B14976.190;44968 B14976.191;40993 B14976.192;45198 B14976.193;41638 B14976.194;45485 B14976.195;41007 B14976.196;45208 B14976.197;41653 B14976.198;45496 B14976.199;45646 B14976.200;45748 B14976.201;45862 B14976.202;46018 B14976.203"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (86161) 67108864, degreeTerms% "12887 1;12892 -1;22944 -1;23812 -1;31367 -1;32913 -1;29246 -1;33455 -1;38920 -1;39530 -1;29264 -1;33465 -1;38930 -1;39551 -1;36026 -1;39980 -1;44321 -1;44423 -1;38479 -1;44832 -1;44895 -1;44968 -1;41564 -1;45198 -1;45409 -1;45485 -1;41584 -1;45208 -1;45421 -1;45496 -1;42946 -1;45748 -1;45934 -1;46018 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12892 B14976.171;22944 B14976.204;23812 B14976.173;31367 B14976.205;32913 B14976.175;29246 B14976.206;33455 B14976.177;38920 B14976.207;39530 B14976.179;29264 B14976.208;33465 B14976.181;38930 B14976.209;39551 B14976.183;36026 B14976.210;39980 B14976.185;44321 B14976.211;44423 B14976.187;38479 B14976.212;44832 B14976.189;44895 B14976.213;44968 B14976.191;41564 B14976.243;45198 B14976.193;45409 B14976.235;45485 B14976.195;41584 B14976.216;45208 B14976.197;45421 B14976.245;45496 B14976.199;42946 B14976.218;45748 B14976.201;45934 B14976.219;46018 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15152
end
