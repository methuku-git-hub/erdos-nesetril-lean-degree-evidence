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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17280
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-942087) 67108864, degreeTerms% "15176 1;15178 -1;36890 -1;39537 -1;39593 -1;41843 -1;37698 -1;42505 -1;42512 -1;43277 -1;40426 -1;45488 -1;45537 -1;46098 -1;42955 -1;46666 -1;46726 -1;47056 -1;40651 -1;46419 -1;46449 -1;47315 -1;43139 -1;47370 -1;47378 -1;47516 -1;43146 -1;47412 -1;47417 -1;47530 -1;43551 -1;47626 -1;47644 -1;47694 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15178 B17280.91;36890 B17280.152;39537 B17280.100;39593 B17280.128;41843 B17280.101;37698 B17280.142;42505 B17280.167;42512 B17280.129;43277 B17280.103;40426 B17280.149;45488 B17280.104;45537 B17280.130;46098 B17280.105;42955 B17280.143;46666 B17280.106;46726 B17280.131;47056 B17280.107;40651 B17280.153;46419 B17280.116;46449 B17280.136;47315 B17280.156;43139 B17280.146;47370 B17280.168;47378 B17280.137;47516 B17280.119;43146 B17280.151;47412 B17280.120;47417 B17280.159;47530 B17280.121;43551 B17280.147;47626 B17280.122;47644 B17280.139;47694 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-425847) 67108864, degreeTerms% "15176 1;15177 -1;36898 -1;39548 -1;39597 -1;41851 -1;40421 -1;45463 -1;45526 -1;46108 -1;37715 -1;42527 -1;42533 -1;43295 -1;42958 -1;46680 -1;46738 -1;47068 -1;40651 -1;46419 -1;46449 -1;47315 -1;43139 -1;47370 -1;47378 -1;47516 -1;43146 -1;47412 -1;47417 -1;47530 -1;43551 -1;47626 -1;47644 -1;47694 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15177 B17280.91;36898 B17280.154;39548 B17280.108;39597 B17280.132;41851 B17280.109;40421 B17280.144;45463 B17280.110;45526 B17280.133;46108 B17280.111;37715 B17280.150;42527 B17280.112;42533 B17280.158;43295 B17280.113;42958 B17280.145;46680 B17280.114;46738 B17280.135;47068 B17280.115;40651 B17280.153;46419 B17280.116;46449 B17280.136;47315 B17280.156;43139 B17280.146;47370 B17280.168;47378 B17280.137;47516 B17280.119;43146 B17280.151;47412 B17280.120;47417 B17280.159;47530 B17280.121;43551 B17280.147;47626 B17280.122;47644 B17280.139;47694 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-250779) 33554432, degreeTerms% "15183 1;15189 -1;27206 -1;30247 -1;34111 -1;36596 -1;34128 -1;36606 -1;41982 -1;42797 -1;39538 -1;41844 -1;42506 -1;43278 -1;45494 -1;46099 -1;46668 -1;47057 -1;39543 -1;41851 -1;45461 -1;46110 -1;42533 -1;43298 -1;46686 -1;47072 -1;46415 -1;47315 -1;47368 -1;47517 -1;47417 -1;47532 -1;47627 -1;47695 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15189 B17280.91;27206 B17280.92;30247 B17280.93;34111 B17280.94;36596 B17280.95;34128 B17280.96;36606 B17280.97;41982 B17280.98;42797 B17280.99;39538 B17280.100;41844 B17280.101;42506 B17280.167;43278 B17280.103;45494 B17280.104;46099 B17280.105;46668 B17280.106;47057 B17280.107;39543 B17280.108;41851 B17280.160;45461 B17280.110;46110 B17280.111;42533 B17280.112;43298 B17280.113;46686 B17280.114;47072 B17280.115;46415 B17280.116;47315 B17280.117;47368 B17280.168;47517 B17280.119;47417 B17280.120;47532 B17280.121;47627 B17280.122;47695 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-103173) 33554432, degreeTerms% "15183 1;15188 -1;27228 -1;30247 -1;34161 -1;36596 -1;34188 -1;36606 -1;42013 -1;42797 -1;39594 -1;41844 -1;42513 -1;43278 -1;45557 -1;46099 -1;46728 -1;47057 -1;39580 -1;41851 -1;45517 -1;46110 -1;42556 -1;43298 -1;46762 -1;47072 -1;46440 -1;47315 -1;47376 -1;47517 -1;47429 -1;47532 -1;47645 -1;47695 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15188 B17280.91;27228 B17280.124;30247 B17280.93;34161 B17280.125;36596 B17280.95;34188 B17280.126;36606 B17280.97;42013 B17280.127;42797 B17280.99;39594 B17280.128;41844 B17280.101;42513 B17280.129;43278 B17280.103;45557 B17280.130;46099 B17280.105;46728 B17280.131;47057 B17280.107;39580 B17280.132;41851 B17280.160;45517 B17280.133;46110 B17280.111;42556 B17280.134;43298 B17280.113;46762 B17280.135;47072 B17280.115;46440 B17280.164;47315 B17280.117;47376 B17280.137;47517 B17280.119;47429 B17280.138;47532 B17280.121;47645 B17280.139;47695 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-243027) 16777216, degreeTerms% "15183 1;15187 -1;30588 -1;34111 -1;34161 -1;36596 -1;37578 -1;41982 -1;42013 -1;42797 -1;37699 -1;42506 -1;42513 -1;43278 -1;42964 -1;46668 -1;46728 -1;47057 -1;40413 -1;45461 -1;45517 -1;46110 -1;42992 -1;46686 -1;46762 -1;47072 -1;43130 -1;47368 -1;47376 -1;47517 -1;43554 -1;47627 -1;47645 -1;47695 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15187 B17280.91;30588 B17280.140;34111 B17280.94;34161 B17280.125;36596 B17280.95;37578 B17280.141;41982 B17280.98;42013 B17280.127;42797 B17280.99;37699 B17280.142;42506 B17280.167;42513 B17280.129;43278 B17280.103;42964 B17280.143;46668 B17280.106;46728 B17280.131;47057 B17280.107;40413 B17280.144;45461 B17280.110;45517 B17280.133;46110 B17280.111;42992 B17280.145;46686 B17280.114;46762 B17280.135;47072 B17280.115;43130 B17280.146;47368 B17280.168;47376 B17280.137;47517 B17280.119;43554 B17280.147;47627 B17280.122;47645 B17280.139;47695 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-622847) 67108864, degreeTerms% "15183 1;15186 -1;30621 -1;34128 -1;34188 -1;36606 -1;37578 -1;41982 -1;42013 -1;42797 -1;40458 -1;45494 -1;45557 -1;46099 -1;42964 -1;46668 -1;46728 -1;47057 -1;37740 -1;42533 -1;42556 -1;43298 -1;42992 -1;46686 -1;46762 -1;47072 -1;43171 -1;47417 -1;47429 -1;47532 -1;43554 -1;47627 -1;47645 -1;47695 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15186 B17280.91;30621 B17280.148;34128 B17280.96;34188 B17280.126;36606 B17280.97;37578 B17280.141;41982 B17280.98;42013 B17280.127;42797 B17280.99;40458 B17280.149;45494 B17280.104;45557 B17280.130;46099 B17280.105;42964 B17280.143;46668 B17280.106;46728 B17280.131;47057 B17280.107;37740 B17280.150;42533 B17280.112;42556 B17280.134;43298 B17280.113;42992 B17280.145;46686 B17280.114;46762 B17280.135;47072 B17280.115;43171 B17280.151;47417 B17280.120;47429 B17280.138;47532 B17280.121;43554 B17280.147;47627 B17280.122;47645 B17280.139;47695 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1094973) 67108864, degreeTerms% "15183 1;15185 -1;36891 -1;39538 -1;39594 -1;41844 -1;37699 -1;42506 -1;42513 -1;43278 -1;40458 -1;45494 -1;45557 -1;46099 -1;42964 -1;46668 -1;46728 -1;47057 -1;40633 -1;46415 -1;46440 -1;47315 -1;43130 -1;47368 -1;47376 -1;47517 -1;43171 -1;47417 -1;47429 -1;47532 -1;43554 -1;47627 -1;47645 -1;47695 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15185 B17280.91;36891 B17280.152;39538 B17280.100;39594 B17280.128;41844 B17280.101;37699 B17280.142;42506 B17280.167;42513 B17280.129;43278 B17280.103;40458 B17280.149;45494 B17280.104;45557 B17280.130;46099 B17280.105;42964 B17280.143;46668 B17280.106;46728 B17280.131;47057 B17280.107;40633 B17280.165;46415 B17280.116;46440 B17280.164;47315 B17280.117;43130 B17280.146;47368 B17280.168;47376 B17280.137;47517 B17280.119;43171 B17280.151;47417 B17280.120;47429 B17280.138;47532 B17280.121;43554 B17280.147;47627 B17280.122;47645 B17280.139;47695 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-232973) 16777216, degreeTerms% "15183 1;15184 -1;36880 -1;39543 -1;39580 -1;41851 -1;40413 -1;45461 -1;45517 -1;46110 -1;37740 -1;42533 -1;42556 -1;43298 -1;42992 -1;46686 -1;46762 -1;47072 -1;40633 -1;46415 -1;46440 -1;47315 -1;43130 -1;47368 -1;47376 -1;47517 -1;43171 -1;47417 -1;47429 -1;47532 -1;43554 -1;47627 -1;47645 -1;47695 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15184 B17280.91;36880 B17280.154;39543 B17280.108;39580 B17280.132;41851 B17280.160;40413 B17280.144;45461 B17280.110;45517 B17280.133;46110 B17280.111;37740 B17280.150;42533 B17280.112;42556 B17280.134;43298 B17280.113;42992 B17280.145;46686 B17280.114;46762 B17280.135;47072 B17280.115;40633 B17280.165;46415 B17280.116;46440 B17280.164;47315 B17280.117;43130 B17280.146;47368 B17280.168;47376 B17280.137;47517 B17280.119;43171 B17280.151;47417 B17280.120;47429 B17280.138;47532 B17280.121;43554 B17280.147;47627 B17280.122;47645 B17280.139;47695 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1146769) 67108864, degreeTerms% "15190 1;15196 -1;27207 -1;30248 -1;34116 -1;36597 -1;34123 -1;36605 -1;41985 -1;42799 -1;39532 -1;41845 -1;42509 -1;43279 -1;45486 -1;46100 -1;46672 -1;47059 -1;39549 -1;41852 -1;45469 -1;46109 -1;42529 -1;43297 -1;46682 -1;47070 -1;46412 -1;47317 -1;47373 -1;47520 -1;47394 -1;47531 -1;47628 -1;47696 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15196 B17280.91;27207 B17280.92;30248 B17280.93;34116 B17280.94;36597 B17280.95;34123 B17280.96;36605 B17280.97;41985 B17280.98;42799 B17280.99;39532 B17280.100;41845 B17280.101;42509 B17280.167;43279 B17280.103;45486 B17280.104;46100 B17280.105;46672 B17280.106;47059 B17280.107;39549 B17280.108;41852 B17280.109;45469 B17280.110;46109 B17280.111;42529 B17280.112;43297 B17280.113;46682 B17280.114;47070 B17280.115;46412 B17280.116;47317 B17280.117;47373 B17280.168;47520 B17280.119;47394 B17280.176;47531 B17280.121;47628 B17280.122;47696 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1929503) 67108864, degreeTerms% "15190 1;15195 -1;27229 -1;30248 -1;34166 -1;36597 -1;34176 -1;36605 -1;42016 -1;42799 -1;39579 -1;41845 -1;42520 -1;43279 -1;45522 -1;46100 -1;46732 -1;47059 -1;39598 -1;41852 -1;45532 -1;46109 -1;42542 -1;43297 -1;46753 -1;47070 -1;46439 -1;47317 -1;47385 -1;47520 -1;47399 -1;47531 -1;47646 -1;47696 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15195 B17280.91;27229 B17280.124;30248 B17280.93;34166 B17280.125;36597 B17280.95;34176 B17280.126;36605 B17280.97;42016 B17280.127;42799 B17280.99;39579 B17280.128;41845 B17280.101;42520 B17280.129;43279 B17280.103;45522 B17280.130;46100 B17280.105;46732 B17280.131;47059 B17280.107;39598 B17280.132;41852 B17280.109;45532 B17280.133;46109 B17280.111;42542 B17280.158;43297 B17280.113;46753 B17280.135;47070 B17280.115;46439 B17280.136;47317 B17280.117;47385 B17280.137;47520 B17280.119;47399 B17280.159;47531 B17280.121;47646 B17280.139;47696 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-905793) 33554432, degreeTerms% "15190 1;15194 -1;30596 -1;34116 -1;34166 -1;36597 -1;37582 -1;41985 -1;42016 -1;42799 -1;37703 -1;42509 -1;42520 -1;43279 -1;42975 -1;46672 -1;46732 -1;47059 -1;40434 -1;45469 -1;45532 -1;46109 -1;42967 -1;46682 -1;46753 -1;47070 -1;43150 -1;47373 -1;47385 -1;47520 -1;43556 -1;47628 -1;47646 -1;47696 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15194 B17280.91;30596 B17280.140;34116 B17280.94;34166 B17280.125;36597 B17280.95;37582 B17280.141;41985 B17280.98;42016 B17280.127;42799 B17280.99;37703 B17280.142;42509 B17280.167;42520 B17280.129;43279 B17280.103;42975 B17280.143;46672 B17280.106;46732 B17280.131;47059 B17280.107;40434 B17280.144;45469 B17280.110;45532 B17280.133;46109 B17280.111;42967 B17280.145;46682 B17280.114;46753 B17280.135;47070 B17280.115;43150 B17280.146;47373 B17280.168;47385 B17280.137;47520 B17280.119;43556 B17280.192;47628 B17280.122;47646 B17280.139;47696 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-94915) 8388608, degreeTerms% "15190 1;15193 -1;30606 -1;34123 -1;34176 -1;36605 -1;37582 -1;41985 -1;42016 -1;42799 -1;40418 -1;45486 -1;45522 -1;46100 -1;42975 -1;46672 -1;46732 -1;47059 -1;37722 -1;42529 -1;42542 -1;43297 -1;42967 -1;46682 -1;46753 -1;47070 -1;43137 -1;47394 -1;47399 -1;47531 -1;43556 -1;47628 -1;47646 -1;47696 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15193 B17280.91;30606 B17280.148;34123 B17280.96;34176 B17280.126;36605 B17280.97;37582 B17280.141;41985 B17280.98;42016 B17280.127;42799 B17280.99;40418 B17280.149;45486 B17280.104;45522 B17280.130;46100 B17280.105;42975 B17280.143;46672 B17280.106;46732 B17280.131;47059 B17280.107;37722 B17280.150;42529 B17280.112;42542 B17280.158;43297 B17280.113;42967 B17280.145;46682 B17280.114;46753 B17280.135;47070 B17280.115;43137 B17280.151;47394 B17280.176;47399 B17280.159;47531 B17280.121;43556 B17280.192;47628 B17280.122;47646 B17280.139;47696 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-204941) 8388608, degreeTerms% "15190 1;15192 -1;36877 -1;39532 -1;39579 -1;41845 -1;37703 -1;42509 -1;42520 -1;43279 -1;40418 -1;45486 -1;45522 -1;46100 -1;42975 -1;46672 -1;46732 -1;47059 -1;40632 -1;46412 -1;46439 -1;47317 -1;43150 -1;47373 -1;47385 -1;47520 -1;43137 -1;47394 -1;47399 -1;47531 -1;43556 -1;47628 -1;47646 -1;47696 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15192 B17280.91;36877 B17280.152;39532 B17280.100;39579 B17280.128;41845 B17280.101;37703 B17280.142;42509 B17280.167;42520 B17280.129;43279 B17280.103;40418 B17280.149;45486 B17280.104;45522 B17280.130;46100 B17280.105;42975 B17280.143;46672 B17280.106;46732 B17280.131;47059 B17280.107;40632 B17280.153;46412 B17280.116;46439 B17280.136;47317 B17280.117;43150 B17280.146;47373 B17280.168;47385 B17280.137;47520 B17280.119;43137 B17280.151;47394 B17280.176;47399 B17280.159;47531 B17280.121;43556 B17280.192;47628 B17280.122;47646 B17280.139;47696 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-88481) 4194304, degreeTerms% "15190 1;15191 -1;36901 -1;39549 -1;39598 -1;41852 -1;40434 -1;45469 -1;45532 -1;46109 -1;37722 -1;42529 -1;42542 -1;43297 -1;42967 -1;46682 -1;46753 -1;47070 -1;40632 -1;46412 -1;46439 -1;47317 -1;43150 -1;47373 -1;47385 -1;47520 -1;43137 -1;47394 -1;47399 -1;47531 -1;43556 -1;47628 -1;47646 -1;47696 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15191 B17280.91;36901 B17280.154;39549 B17280.108;39598 B17280.132;41852 B17280.109;40434 B17280.144;45469 B17280.110;45532 B17280.133;46109 B17280.111;37722 B17280.150;42529 B17280.112;42542 B17280.158;43297 B17280.113;42967 B17280.145;46682 B17280.114;46753 B17280.135;47070 B17280.115;40632 B17280.153;46412 B17280.116;46439 B17280.136;47317 B17280.117;43150 B17280.146;47373 B17280.168;47385 B17280.137;47520 B17280.119;43137 B17280.151;47394 B17280.176;47399 B17280.159;47531 B17280.121;43556 B17280.192;47628 B17280.122;47646 B17280.139;47696 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-632273) 33554432, degreeTerms% "15197 1;15203 -1;27208 -1;30249 -1;34129 -1;36607 -1;34140 -1;36614 -1;41989 -1;42807 -1;39514 -1;41833 -1;42511 -1;43280 -1;45470 -1;46112 -1;46689 -1;47074 -1;39550 -1;41853 -1;45495 -1;46123 -1;42544 -1;43300 -1;46714 -1;47082 -1;46394 -1;47309 -1;47375 -1;47521 -1;47401 -1;47533 -1;47629 -1;47697 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15203 B17280.91;27208 B17280.92;30249 B17280.93;34129 B17280.94;36607 B17280.95;34140 B17280.96;36614 B17280.97;41989 B17280.98;42807 B17280.99;39514 B17280.100;41833 B17280.193;42511 B17280.102;43280 B17280.103;45470 B17280.104;46112 B17280.105;46689 B17280.106;47074 B17280.107;39550 B17280.108;41853 B17280.160;45495 B17280.110;46123 B17280.111;42544 B17280.112;43300 B17280.113;46714 B17280.114;47082 B17280.115;46394 B17280.116;47309 B17280.194;47375 B17280.118;47521 B17280.119;47401 B17280.120;47533 B17280.157;47629 B17280.122;47697 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-138123) 8388608, degreeTerms% "15197 1;15202 -1;27230 -1;30249 -1;34189 -1;36607 -1;34192 -1;36614 -1;42030 -1;42807 -1;39569 -1;41833 -1;42551 -1;43280 -1;45546 -1;46112 -1;46765 -1;47074 -1;39599 -1;41853 -1;45558 -1;46123 -1;42558 -1;43300 -1;46770 -1;47082 -1;46426 -1;47309 -1;47419 -1;47521 -1;47423 -1;47533 -1;47647 -1;47697 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15202 B17280.91;27230 B17280.124;30249 B17280.93;34189 B17280.125;36607 B17280.95;34192 B17280.126;36614 B17280.97;42030 B17280.127;42807 B17280.99;39569 B17280.128;41833 B17280.193;42551 B17280.183;43280 B17280.103;45546 B17280.130;46112 B17280.105;46765 B17280.131;47074 B17280.107;39599 B17280.132;41853 B17280.160;45558 B17280.133;46123 B17280.111;42558 B17280.134;43300 B17280.113;46770 B17280.135;47082 B17280.115;46426 B17280.136;47309 B17280.194;47419 B17280.184;47521 B17280.119;47423 B17280.138;47533 B17280.157;47647 B17280.139;47697 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-457987) 16777216, degreeTerms% "15197 1;15201 -1;30622 -1;34129 -1;34189 -1;36607 -1;37598 -1;41989 -1;42030 -1;42807 -1;37730 -1;42511 -1;42551 -1;43280 -1;43009 -1;46689 -1;46765 -1;47074 -1;40464 -1;45495 -1;45558 -1;46123 -1;43016 -1;46714 -1;46770 -1;47082 -1;43172 -1;47375 -1;47419 -1;47521 -1;43567 -1;47629 -1;47647 -1;47697 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15201 B17280.91;30622 B17280.140;34129 B17280.94;34189 B17280.125;36607 B17280.95;37598 B17280.141;41989 B17280.98;42030 B17280.127;42807 B17280.99;37730 B17280.142;42511 B17280.102;42551 B17280.183;43280 B17280.103;43009 B17280.143;46689 B17280.106;46765 B17280.131;47074 B17280.107;40464 B17280.144;45495 B17280.110;45558 B17280.133;46123 B17280.111;43016 B17280.145;46714 B17280.114;46770 B17280.135;47082 B17280.115;43172 B17280.146;47375 B17280.118;47419 B17280.184;47521 B17280.119;43567 B17280.147;47629 B17280.122;47647 B17280.139;47697 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-474791) 16777216, degreeTerms% "15197 1;15200 -1;30627 -1;34140 -1;34192 -1;36614 -1;37598 -1;41989 -1;42030 -1;42807 -1;40445 -1;45470 -1;45546 -1;46112 -1;43009 -1;46689 -1;46765 -1;47074 -1;37749 -1;42544 -1;42558 -1;43300 -1;43016 -1;46714 -1;46770 -1;47082 -1;43184 -1;47401 -1;47423 -1;47533 -1;43567 -1;47629 -1;47647 -1;47697 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15200 B17280.91;30627 B17280.148;34140 B17280.96;34192 B17280.126;36614 B17280.97;37598 B17280.141;41989 B17280.98;42030 B17280.127;42807 B17280.99;40445 B17280.149;45470 B17280.104;45546 B17280.130;46112 B17280.105;43009 B17280.143;46689 B17280.106;46765 B17280.131;47074 B17280.107;37749 B17280.150;42544 B17280.112;42558 B17280.134;43300 B17280.113;43016 B17280.145;46714 B17280.114;46770 B17280.135;47082 B17280.115;43184 B17280.151;47401 B17280.120;47423 B17280.138;47533 B17280.157;43567 B17280.147;47629 B17280.122;47647 B17280.139;47697 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-268077) 33554432, degreeTerms% "15197 1;15199 -1;36863 -1;39514 -1;39569 -1;41833 -1;37730 -1;42511 -1;42551 -1;43280 -1;40445 -1;45470 -1;45546 -1;46112 -1;43009 -1;46689 -1;46765 -1;47074 -1;40634 -1;46394 -1;46426 -1;47309 -1;43172 -1;47375 -1;47419 -1;47521 -1;43184 -1;47401 -1;47423 -1;47533 -1;43567 -1;47629 -1;47647 -1;47697 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15199 B17280.91;36863 B17280.152;39514 B17280.100;39569 B17280.128;41833 B17280.193;37730 B17280.142;42511 B17280.102;42551 B17280.183;43280 B17280.103;40445 B17280.149;45470 B17280.104;45546 B17280.130;46112 B17280.105;43009 B17280.143;46689 B17280.106;46765 B17280.131;47074 B17280.107;40634 B17280.153;46394 B17280.116;46426 B17280.136;47309 B17280.194;43172 B17280.146;47375 B17280.118;47419 B17280.184;47521 B17280.119;43184 B17280.151;47401 B17280.120;47423 B17280.138;47533 B17280.157;43567 B17280.147;47629 B17280.122;47647 B17280.139;47697 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-860373) 33554432, degreeTerms% "15197 1;15198 -1;36907 -1;39550 -1;39599 -1;41853 -1;40464 -1;45495 -1;45558 -1;46123 -1;37749 -1;42544 -1;42558 -1;43300 -1;43016 -1;46714 -1;46770 -1;47082 -1;40634 -1;46394 -1;46426 -1;47309 -1;43172 -1;47375 -1;47419 -1;47521 -1;43184 -1;47401 -1;47423 -1;47533 -1;43567 -1;47629 -1;47647 -1;47697 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15198 B17280.91;36907 B17280.154;39550 B17280.108;39599 B17280.132;41853 B17280.160;40464 B17280.144;45495 B17280.110;45558 B17280.133;46123 B17280.111;37749 B17280.150;42544 B17280.112;42558 B17280.134;43300 B17280.113;43016 B17280.145;46714 B17280.114;46770 B17280.135;47082 B17280.115;40634 B17280.153;46394 B17280.116;46426 B17280.136;47309 B17280.194;43172 B17280.146;47375 B17280.118;47419 B17280.184;47521 B17280.119;43184 B17280.151;47401 B17280.120;47423 B17280.138;47533 B17280.157;43567 B17280.147;47629 B17280.122;47647 B17280.139;47697 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1069369) 33554432, degreeTerms% "15204 1;15208 -1;27209 -1;30250 -1;34130 -2;36608 -2;41990 -1;42808 -1;39517 -2;41836 -2;42514 -2;43282 -2;45472 -2;46114 -2;46691 -2;47075 -2;46395 -1;47310 -1;47377 -2;47523 -2;47630 -1;47698 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15208 B17280.155;27209 B17280.92;30250 B17280.93;34130 B17280.94;36608 B17280.95;34130 B17280.96;36608 B17280.97;41990 B17280.98;42808 B17280.99;39517 B17280.100;41836 B17280.193;42514 B17280.102;43282 B17280.103;45472 B17280.104;46114 B17280.105;46691 B17280.106;47075 B17280.107;39517 B17280.108;41836 B17280.160;45472 B17280.110;46114 B17280.111;42514 B17280.112;43282 B17280.113;46691 B17280.114;47075 B17280.115;46395 B17280.116;47310 B17280.194;47377 B17280.118;47523 B17280.119;47377 B17280.120;47523 B17280.157;47630 B17280.122;47698 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1319143) 33554432, degreeTerms% "15204 1;15207 -1;27231 -1;30250 -1;34190 -2;36608 -2;42031 -1;42808 -1;39574 -2;41836 -2;42553 -2;43282 -2;45549 -2;46114 -2;46766 -2;47075 -2;46429 -1;47310 -1;47420 -2;47523 -2;47648 -1;47698 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15207 B17280.155;27231 B17280.124;30250 B17280.93;34190 B17280.125;36608 B17280.95;34190 B17280.126;36608 B17280.97;42031 B17280.127;42808 B17280.99;39574 B17280.128;41836 B17280.193;42553 B17280.183;43282 B17280.103;45549 B17280.130;46114 B17280.105;46766 B17280.131;47075 B17280.107;39574 B17280.132;41836 B17280.160;45549 B17280.133;46114 B17280.111;42553 B17280.134;43282 B17280.113;46766 B17280.135;47075 B17280.115;46429 B17280.136;47310 B17280.194;47420 B17280.184;47523 B17280.119;47420 B17280.138;47523 B17280.157;47648 B17280.139;47698 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-981807) 67108864, degreeTerms% "15204 1;15206 -1;30623 -1;34130 -1;34190 -1;36608 -1;37599 -1;41990 -1;42031 -1;42808 -1;37735 -1;42514 -1;42553 -1;43282 -1;43012 -2;46691 -2;46766 -2;47075 -2;40451 -1;45472 -1;45549 -1;46114 -1;43175 -1;47377 -1;47420 -1;47523 -1;43569 -1;47630 -1;47648 -1;47698 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15206 B17280.155;30623 B17280.140;34130 B17280.94;34190 B17280.125;36608 B17280.95;37599 B17280.141;41990 B17280.98;42031 B17280.127;42808 B17280.99;37735 B17280.142;42514 B17280.102;42553 B17280.183;43282 B17280.103;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B17280.107;40451 B17280.144;45472 B17280.110;45549 B17280.133;46114 B17280.111;43012 B17280.145;46691 B17280.114;46766 B17280.135;47075 B17280.115;43175 B17280.146;47377 B17280.118;47420 B17280.184;47523 B17280.119;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-981807) 67108864, degreeTerms% "15204 1;15206 -1;30623 -1;34130 -1;34190 -1;36608 -1;37599 -1;41990 -1;42031 -1;42808 -1;40451 -1;45472 -1;45549 -1;46114 -1;43012 -2;46691 -2;46766 -2;47075 -2;37735 -1;42514 -1;42553 -1;43282 -1;43175 -1;47377 -1;47420 -1;47523 -1;43569 -1;47630 -1;47648 -1;47698 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15206 B17280.155;30623 B17280.140;34130 B17280.94;34190 B17280.125;36608 B17280.95;37599 B17280.141;41990 B17280.98;42031 B17280.127;42808 B17280.99;37735 B17280.142;42514 B17280.102;42553 B17280.183;43282 B17280.103;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B17280.107;40451 B17280.144;45472 B17280.110;45549 B17280.133;46114 B17280.111;43012 B17280.145;46691 B17280.114;46766 B17280.135;47075 B17280.115;43175 B17280.146;47377 B17280.118;47420 B17280.184;47523 B17280.119;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1085131) 67108864, degreeTerms% "15204 1;15205 -1;36872 -1;39517 -1;39574 -1;41836 -1;37735 -1;42514 -1;42553 -1;43282 -1;40451 -1;45472 -1;45549 -1;46114 -1;43012 -1;46691 -1;46766 -1;47075 -1;40637 -1;46395 -1;46429 -1;47310 -1;43175 -2;47377 -2;47420 -2;47523 -2;43569 -1;47630 -1;47648 -1;47698 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15205 B17280.155;36872 B17280.152;39517 B17280.100;39574 B17280.128;41836 B17280.193;37735 B17280.142;42514 B17280.102;42553 B17280.183;43282 B17280.103;40451 B17280.149;45472 B17280.104;45549 B17280.130;46114 B17280.105;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B17280.107;40637 B17280.153;46395 B17280.116;46429 B17280.136;47310 B17280.194;43175 B17280.146;47377 B17280.118;47420 B17280.184;47523 B17280.119;43175 B17280.151;47377 B17280.120;47420 B17280.138;47523 B17280.157;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1085131) 67108864, degreeTerms% "15204 1;15205 -1;36872 -1;39517 -1;39574 -1;41836 -1;40451 -1;45472 -1;45549 -1;46114 -1;37735 -1;42514 -1;42553 -1;43282 -1;43012 -1;46691 -1;46766 -1;47075 -1;40637 -1;46395 -1;46429 -1;47310 -1;43175 -2;47377 -2;47420 -2;47523 -2;43569 -1;47630 -1;47648 -1;47698 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15205 B17280.155;36872 B17280.152;39517 B17280.100;39574 B17280.128;41836 B17280.193;37735 B17280.142;42514 B17280.102;42553 B17280.183;43282 B17280.103;40451 B17280.149;45472 B17280.104;45549 B17280.130;46114 B17280.105;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B17280.107;40637 B17280.153;46395 B17280.116;46429 B17280.136;47310 B17280.194;43175 B17280.146;47377 B17280.118;47420 B17280.184;47523 B17280.119;43175 B17280.151;47377 B17280.120;47420 B17280.138;47523 B17280.157;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-847157) 67108864, degreeTerms% "15209 1;15214 -1;27213 -1;30252 -1;34137 -1;36609 -1;34148 -1;36616 -1;41999 -1;42809 -1;39519 -1;41838 -1;42519 -1;43283 -1;45478 -1;46115 -1;46697 -1;47076 -1;39557 -1;41855 -1;45504 -1;46124 -1;42548 -1;43301 -1;46721 -1;47083 -1;46399 -1;47312 -1;47383 -1;47524 -1;47406 -1;47534 -1;47635 -1;47699 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15214 B17280.166;27213 B17280.92;30252 B17280.93;34137 B17280.94;36609 B17280.95;34148 B17280.96;36616 B17280.97;41999 B17280.98;42809 B17280.99;39519 B17280.100;41838 B17280.193;42519 B17280.102;43283 B17280.103;45478 B17280.104;46115 B17280.105;46697 B17280.106;47076 B17280.107;39557 B17280.108;41855 B17280.160;45504 B17280.110;46124 B17280.111;42548 B17280.112;43301 B17280.113;46721 B17280.114;47083 B17280.115;46399 B17280.116;47312 B17280.194;47383 B17280.118;47524 B17280.119;47406 B17280.120;47534 B17280.157;47635 B17280.122;47699 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-847157) 67108864, degreeTerms% "15209 1;15214 -1;27213 -1;30252 -1;34137 -1;36609 -1;34148 -1;36616 -1;41999 -1;42809 -1;39519 -1;41838 -1;42519 -1;43283 -1;45478 -1;46115 -1;46697 -1;47076 -1;39557 -1;41855 -1;45504 -1;46124 -1;42548 -1;43301 -1;46721 -1;47083 -1;46399 -1;47312 -1;47383 -1;47524 -1;47406 -1;47534 -1;47635 -1;47699 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1276503) 67108864, degreeTerms% "15209 1;15213 -1;30624 -1;34137 -2;36609 -1;37600 -1;41999 -2;42809 -1;37731 -1;42519 -2;43283 -1;43010 -1;46697 -2;47076 -1;40465 -1;45504 -2;46124 -1;43017 -1;46721 -2;47083 -1;43173 -1;47383 -2;47524 -1;43568 -1;47635 -2;47699 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15213 B17280.91;30624 B17280.140;34137 B17280.94;34137 B17280.125;36609 B17280.95;37600 B17280.141;41999 B17280.98;41999 B17280.127;42809 B17280.99;37731 B17280.142;42519 B17280.102;42519 B17280.183;43283 B17280.103;43010 B17280.143;46697 B17280.106;46697 B17280.131;47076 B17280.107;40465 B17280.144;45504 B17280.110;45504 B17280.133;46124 B17280.111;43017 B17280.145;46721 B17280.114;46721 B17280.135;47083 B17280.115;43173 B17280.146;47383 B17280.118;47383 B17280.184;47524 B17280.119;43568 B17280.147;47635 B17280.122;47635 B17280.139;47699 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-79173) 4194304, degreeTerms% "15209 1;15212 -1;30628 -1;34148 -2;36616 -1;37600 -1;41999 -2;42809 -1;40446 -1;45478 -2;46115 -1;43010 -1;46697 -2;47076 -1;37750 -1;42548 -2;43301 -1;43017 -1;46721 -2;47083 -1;43185 -1;47406 -2;47534 -1;43568 -1;47635 -2;47699 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15212 B17280.91;30628 B17280.148;34148 B17280.96;34148 B17280.126;36616 B17280.97;37600 B17280.141;41999 B17280.98;41999 B17280.127;42809 B17280.99;40446 B17280.149;45478 B17280.104;45478 B17280.130;46115 B17280.105;43010 B17280.143;46697 B17280.106;46697 B17280.131;47076 B17280.107;37750 B17280.150;42548 B17280.112;42548 B17280.134;43301 B17280.113;43017 B17280.145;46721 B17280.114;46721 B17280.135;47083 B17280.115;43185 B17280.151;47406 B17280.120;47406 B17280.138;47534 B17280.157;43568 B17280.147;47635 B17280.122;47635 B17280.139;47699 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-326853) 16777216, degreeTerms% "15209 1;15211 -1;36864 -1;39519 -2;41838 -1;37731 -1;42519 -2;43283 -1;40446 -1;45478 -2;46115 -1;43010 -1;46697 -2;47076 -1;40635 -1;46399 -2;47312 -1;43173 -1;47383 -2;47524 -1;43185 -1;47406 -2;47534 -1;43568 -1;47635 -2;47699 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15211 B17280.91;36864 B17280.152;39519 B17280.100;39519 B17280.128;41838 B17280.193;37731 B17280.142;42519 B17280.102;42519 B17280.183;43283 B17280.103;40446 B17280.149;45478 B17280.104;45478 B17280.130;46115 B17280.105;43010 B17280.143;46697 B17280.106;46697 B17280.131;47076 B17280.107;40635 B17280.153;46399 B17280.116;46399 B17280.136;47312 B17280.194;43173 B17280.146;47383 B17280.118;47383 B17280.184;47524 B17280.119;43185 B17280.151;47406 B17280.120;47406 B17280.138;47534 B17280.157;43568 B17280.147;47635 B17280.122;47635 B17280.139;47699 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-77325) 4194304, degreeTerms% "15209 1;15210 -1;36908 -1;39557 -2;41855 -1;40465 -1;45504 -2;46124 -1;37750 -1;42548 -2;43301 -1;43017 -1;46721 -2;47083 -1;40635 -1;46399 -2;47312 -1;43173 -1;47383 -2;47524 -1;43185 -1;47406 -2;47534 -1;43568 -1;47635 -2;47699 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15210 B17280.91;36908 B17280.154;39557 B17280.108;39557 B17280.132;41855 B17280.160;40465 B17280.144;45504 B17280.110;45504 B17280.133;46124 B17280.111;37750 B17280.150;42548 B17280.112;42548 B17280.134;43301 B17280.113;43017 B17280.145;46721 B17280.114;46721 B17280.135;47083 B17280.115;40635 B17280.153;46399 B17280.116;46399 B17280.136;47312 B17280.194;43173 B17280.146;47383 B17280.118;47383 B17280.184;47524 B17280.119;43185 B17280.151;47406 B17280.120;47406 B17280.138;47534 B17280.157;43568 B17280.147;47635 B17280.122;47635 B17280.139;47699 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1055707) 67108864, degreeTerms% "15215 1;15218 -1;27214 -1;30253 -1;34138 -1;36610 -2;34147 -1;42000 -1;42810 -1;39524 -1;41841 -2;42521 -1;43285 -2;45481 -1;46117 -2;46698 -1;47077 -2;39552 -1;45501 -1;42546 -1;46720 -1;46402 -1;47313 -1;47384 -1;47526 -2;47405 -1;47636 -1;47700 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15218 B17280.169;27214 B17280.92;30253 B17280.93;34138 B17280.94;36610 B17280.95;34147 B17280.96;36610 B17280.170;42000 B17280.98;42810 B17280.99;39524 B17280.100;41841 B17280.193;42521 B17280.102;43285 B17280.103;45481 B17280.104;46117 B17280.105;46698 B17280.106;47077 B17280.107;39552 B17280.108;41841 B17280.187;45501 B17280.110;46117 B17280.172;42546 B17280.112;43285 B17280.174;46720 B17280.114;47077 B17280.175;46402 B17280.116;47313 B17280.194;47384 B17280.118;47526 B17280.119;47405 B17280.120;47526 B17280.177;47636 B17280.122;47700 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1055707) 67108864, degreeTerms% "15215 1;15218 -1;27214 -1;30253 -1;34147 -1;36610 -2;34138 -1;42000 -1;42810 -1;39552 -1;41841 -2;42546 -1;43285 -2;45501 -1;46117 -2;46720 -1;47077 -2;39524 -1;45481 -1;42521 -1;46698 -1;46402 -1;47313 -1;47405 -1;47526 -2;47384 -1;47636 -1;47700 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15218 B17280.169;27214 B17280.92;30253 B17280.93;34138 B17280.94;36610 B17280.95;34147 B17280.96;36610 B17280.170;42000 B17280.98;42810 B17280.99;39524 B17280.100;41841 B17280.193;42521 B17280.102;43285 B17280.103;45481 B17280.104;46117 B17280.105;46698 B17280.106;47077 B17280.107;39552 B17280.108;41841 B17280.187;45501 B17280.110;46117 B17280.172;42546 B17280.112;43285 B17280.174;46720 B17280.114;47077 B17280.175;46402 B17280.116;47313 B17280.194;47384 B17280.118;47526 B17280.119;47405 B17280.120;47526 B17280.177;47636 B17280.122;47700 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-257261) 16777216, degreeTerms% "15215 1;15217 -1;30625 -1;34138 -1;34147 -1;36610 -1;37601 -1;42000 -2;42810 -1;37737 -1;42521 -1;42546 -1;43285 -1;43013 -2;46698 -2;46720 -2;47077 -2;40452 -1;45501 -1;45481 -1;46117 -1;43176 -1;47384 -1;47405 -1;47526 -1;43570 -1;47636 -2;47700 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15217 B17280.169;30625 B17280.140;34138 B17280.94;34147 B17280.125;36610 B17280.95;37601 B17280.141;42000 B17280.98;42000 B17280.178;42810 B17280.99;37737 B17280.142;42521 B17280.102;42546 B17280.183;43285 B17280.103;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B17280.107;40452 B17280.195;45501 B17280.110;45481 B17280.133;46117 B17280.172;43013 B17280.179;46720 B17280.114;46698 B17280.135;47077 B17280.175;43176 B17280.146;47384 B17280.118;47405 B17280.184;47526 B17280.119;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-257261) 16777216, degreeTerms% "15215 1;15217 -1;30625 -1;34147 -1;34138 -1;36610 -1;37601 -1;42000 -2;42810 -1;40452 -1;45481 -1;45501 -1;46117 -1;43013 -2;46698 -2;46720 -2;47077 -2;37737 -1;42546 -1;42521 -1;43285 -1;43176 -1;47405 -1;47384 -1;47526 -1;43570 -1;47636 -2;47700 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15217 B17280.169;30625 B17280.140;34138 B17280.94;34147 B17280.125;36610 B17280.95;37601 B17280.141;42000 B17280.98;42000 B17280.178;42810 B17280.99;37737 B17280.142;42521 B17280.102;42546 B17280.183;43285 B17280.103;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B17280.107;40452 B17280.195;45501 B17280.110;45481 B17280.133;46117 B17280.172;43013 B17280.179;46720 B17280.114;46698 B17280.135;47077 B17280.175;43176 B17280.146;47384 B17280.118;47405 B17280.184;47526 B17280.119;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-946661) 67108864, degreeTerms% "15215 1;15216 -1;36874 -1;39524 -1;39552 -1;41841 -1;37737 -1;42521 -1;42546 -1;43285 -1;40452 -1;45481 -1;45501 -1;46117 -1;43013 -1;46698 -1;46720 -1;47077 -1;40638 -1;46402 -2;47313 -1;43176 -2;47384 -2;47405 -2;47526 -2;43570 -1;47636 -2;47700 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15216 B17280.169;36874 B17280.152;39524 B17280.100;39552 B17280.128;41841 B17280.193;37737 B17280.142;42521 B17280.102;42546 B17280.183;43285 B17280.103;40452 B17280.149;45481 B17280.104;45501 B17280.130;46117 B17280.105;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B17280.107;40638 B17280.153;46402 B17280.116;46402 B17280.164;47313 B17280.194;43176 B17280.146;47384 B17280.118;47405 B17280.184;47526 B17280.119;43176 B17280.182;47405 B17280.120;47384 B17280.138;47526 B17280.177;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-946661) 67108864, degreeTerms% "15215 1;15216 -1;36874 -1;39552 -1;39524 -1;41841 -1;40452 -1;45501 -1;45481 -1;46117 -1;37737 -1;42546 -1;42521 -1;43285 -1;43013 -1;46720 -1;46698 -1;47077 -1;40638 -1;46402 -2;47313 -1;43176 -2;47384 -2;47405 -2;47526 -2;43570 -1;47636 -2;47700 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15216 B17280.169;36874 B17280.152;39524 B17280.100;39552 B17280.128;41841 B17280.193;37737 B17280.142;42521 B17280.102;42546 B17280.183;43285 B17280.103;40452 B17280.149;45481 B17280.104;45501 B17280.130;46117 B17280.105;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B17280.107;40638 B17280.153;46402 B17280.116;46402 B17280.164;47313 B17280.194;43176 B17280.146;47384 B17280.118;47405 B17280.184;47526 B17280.119;43176 B17280.182;47405 B17280.120;47384 B17280.138;47526 B17280.177;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-598957) 33554432, degreeTerms% "15219 1;15225 -1;27215 -1;30255 -1;34133 -1;36611 -1;34143 -1;36618 -1;41992 -1;42811 -1;39525 -1;41845 -1;42516 -1;43286 -1;45476 -1;46118 -1;46693 -1;47078 -1;39558 -1;41859 -1;45499 -1;46125 -1;42528 -1;43302 -1;46716 -1;47084 -1;46407 -1;47317 -1;47382 -1;47528 -1;47404 -1;47536 -1;47637 -1;47701 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15225 B17280.91;27215 B17280.92;30255 B17280.93;34133 B17280.94;36611 B17280.95;34143 B17280.96;36618 B17280.97;41992 B17280.98;42811 B17280.99;39525 B17280.100;41845 B17280.193;42516 B17280.102;43286 B17280.103;45476 B17280.104;46118 B17280.105;46693 B17280.106;47078 B17280.107;39558 B17280.108;41859 B17280.160;45499 B17280.110;46125 B17280.111;42528 B17280.173;43302 B17280.113;46716 B17280.114;47084 B17280.115;46407 B17280.116;47317 B17280.161;47382 B17280.118;47528 B17280.119;47404 B17280.120;47536 B17280.157;47637 B17280.122;47701 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1065481) 67108864, degreeTerms% "15219 1;15224 -1;27232 -1;30255 -1;34171 -1;36611 -1;34172 -1;36618 -1;42011 -1;42811 -1;39575 -1;41845 -1;42530 -1;43286 -1;45535 -1;46118 -1;46739 -1;47078 -1;39600 -1;41859 -1;45538 -1;46125 -1;42534 -1;43302 -1;46740 -1;47084 -1;46434 -1;47317 -1;47413 -1;47528 -1;47416 -1;47536 -1;47649 -1;47701 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15224 B17280.91;27232 B17280.124;30255 B17280.93;34171 B17280.125;36611 B17280.95;34172 B17280.126;36618 B17280.97;42011 B17280.127;42811 B17280.99;39575 B17280.128;41845 B17280.193;42530 B17280.129;43286 B17280.103;45535 B17280.130;46118 B17280.105;46739 B17280.131;47078 B17280.107;39600 B17280.132;41859 B17280.160;45538 B17280.133;46125 B17280.111;42534 B17280.158;43302 B17280.113;46740 B17280.135;47084 B17280.115;46434 B17280.136;47317 B17280.161;47413 B17280.137;47528 B17280.119;47416 B17280.159;47536 B17280.157;47649 B17280.139;47701 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15931) 1048576, degreeTerms% "15219 1;15223 -1;30601 -1;34133 -1;34171 -1;36611 -1;37575 -1;41992 -1;42011 -1;42811 -1;37712 -1;42516 -1;42530 -1;43286 -1;42960 -1;46693 -1;46739 -1;47078 -1;40427 -1;45499 -1;45538 -1;46125 -1;42962 -1;46716 -1;46740 -1;47084 -1;43142 -1;47382 -1;47413 -1;47528 -1;43552 -1;47637 -1;47649 -1;47701 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15223 B17280.91;30601 B17280.140;34133 B17280.94;34171 B17280.125;36611 B17280.95;37575 B17280.141;41992 B17280.98;42011 B17280.127;42811 B17280.99;37712 B17280.142;42516 B17280.102;42530 B17280.129;43286 B17280.103;42960 B17280.143;46693 B17280.106;46739 B17280.131;47078 B17280.107;40427 B17280.144;45499 B17280.110;45538 B17280.133;46125 B17280.111;42962 B17280.145;46716 B17280.114;46740 B17280.135;47084 B17280.115;43142 B17280.146;47382 B17280.118;47413 B17280.137;47528 B17280.119;43552 B17280.147;47637 B17280.122;47649 B17280.139;47701 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-513903) 33554432, degreeTerms% "15219 1;15222 -1;30602 -1;34143 -1;34172 -1;36618 -1;37575 -1;41992 -1;42011 -1;42811 -1;40423 -1;45476 -1;45535 -1;46118 -1;42960 -1;46693 -1;46739 -1;47078 -1;37716 -1;42528 -1;42534 -1;43302 -1;42962 -1;46716 -1;46740 -1;47084 -1;43144 -1;47404 -1;47416 -1;47536 -1;43552 -1;47637 -1;47649 -1;47701 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15222 B17280.91;30602 B17280.148;34143 B17280.96;34172 B17280.126;36618 B17280.97;37575 B17280.141;41992 B17280.98;42011 B17280.127;42811 B17280.99;40423 B17280.149;45476 B17280.104;45535 B17280.130;46118 B17280.105;42960 B17280.143;46693 B17280.106;46739 B17280.131;47078 B17280.107;37716 B17280.150;42528 B17280.173;42534 B17280.158;43302 B17280.113;42962 B17280.145;46716 B17280.114;46740 B17280.135;47084 B17280.115;43144 B17280.151;47404 B17280.120;47416 B17280.159;47536 B17280.157;43552 B17280.147;47637 B17280.122;47649 B17280.139;47701 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-34441) 2097152, degreeTerms% "15219 1;15221 -1;36869 -1;39525 -1;39575 -1;41845 -1;37712 -1;42516 -1;42530 -1;43286 -1;40423 -1;45476 -1;45535 -1;46118 -1;42960 -1;46693 -1;46739 -1;47078 -1;40640 -1;46407 -1;46434 -1;47317 -1;43142 -1;47382 -1;47413 -1;47528 -1;43144 -1;47404 -1;47416 -1;47536 -1;43552 -1;47637 -1;47649 -1;47701 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15221 B17280.91;36869 B17280.152;39525 B17280.100;39575 B17280.128;41845 B17280.193;37712 B17280.142;42516 B17280.102;42530 B17280.129;43286 B17280.103;40423 B17280.149;45476 B17280.104;45535 B17280.130;46118 B17280.105;42960 B17280.143;46693 B17280.106;46739 B17280.131;47078 B17280.107;40640 B17280.153;46407 B17280.116;46434 B17280.136;47317 B17280.161;43142 B17280.146;47382 B17280.118;47413 B17280.137;47528 B17280.119;43144 B17280.151;47404 B17280.120;47416 B17280.159;47536 B17280.157;43552 B17280.147;47637 B17280.122;47649 B17280.139;47701 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-917103) 67108864, degreeTerms% "15219 1;15220 -1;36899 -1;39558 -1;39600 -1;41859 -1;40427 -1;45499 -1;45538 -1;46125 -1;37716 -1;42528 -1;42534 -1;43302 -1;42962 -1;46716 -1;46740 -1;47084 -1;40640 -1;46407 -1;46434 -1;47317 -1;43142 -1;47382 -1;47413 -1;47528 -1;43144 -1;47404 -1;47416 -1;47536 -1;43552 -1;47637 -1;47649 -1;47701 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15220 B17280.91;36899 B17280.154;39558 B17280.108;39600 B17280.132;41859 B17280.160;40427 B17280.144;45499 B17280.110;45538 B17280.133;46125 B17280.111;37716 B17280.150;42528 B17280.173;42534 B17280.158;43302 B17280.113;42962 B17280.145;46716 B17280.114;46740 B17280.135;47084 B17280.115;40640 B17280.153;46407 B17280.116;46434 B17280.136;47317 B17280.161;43142 B17280.146;47382 B17280.118;47413 B17280.137;47528 B17280.119;43144 B17280.151;47404 B17280.120;47416 B17280.159;47536 B17280.157;43552 B17280.147;47637 B17280.122;47649 B17280.139;47701 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1061) 131072, degreeTerms% "15226 1;15232 -1;27216 -1;30256 -1;34134 -1;36612 -1;34149 -1;36621 -1;41994 -1;42813 -1;39526 -1;41846 -1;42518 -1;43287 -1;45482 -1;46119 -1;46695 -1;47079 -1;39553 -1;41857 -1;45497 -1;46127 -1;42549 -1;43304 -1;46722 -1;47087 -1;46403 -1;47316 -1;47381 -1;47529 -1;47409 -1;47538 -1;47638 -1;47702 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15232 B17280.91;27216 B17280.92;30256 B17280.93;34134 B17280.94;36612 B17280.95;34149 B17280.96;36621 B17280.97;41994 B17280.98;42813 B17280.99;39526 B17280.100;41846 B17280.193;42518 B17280.102;43287 B17280.103;45482 B17280.104;46119 B17280.105;46695 B17280.106;47079 B17280.107;39553 B17280.108;41857 B17280.160;45497 B17280.110;46127 B17280.111;42549 B17280.112;43304 B17280.113;46722 B17280.114;47087 B17280.115;46403 B17280.116;47316 B17280.194;47381 B17280.118;47529 B17280.119;47409 B17280.120;47538 B17280.157;47638 B17280.122;47702 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-862885) 33554432, degreeTerms% "15226 1;15231 -1;27233 -1;30256 -1;34177 -1;36612 -1;34193 -1;36621 -1;42024 -1;42813 -1;39576 -1;41846 -1;42539 -1;43287 -1;45550 -1;46119 -1;46754 -1;47079 -1;39581 -1;41857 -1;45523 -1;46127 -1;42557 -1;43304 -1;46771 -1;47087 -1;46430 -1;47316 -1;47395 -1;47529 -1;47426 -1;47538 -1;47650 -1;47702 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15231 B17280.91;27233 B17280.124;30256 B17280.93;34177 B17280.125;36612 B17280.95;34193 B17280.126;36621 B17280.97;42024 B17280.127;42813 B17280.99;39576 B17280.128;41846 B17280.193;42539 B17280.129;43287 B17280.103;45550 B17280.130;46119 B17280.105;46754 B17280.131;47079 B17280.107;39581 B17280.132;41857 B17280.160;45523 B17280.133;46127 B17280.111;42557 B17280.158;43304 B17280.113;46771 B17280.135;47087 B17280.115;46430 B17280.136;47316 B17280.194;47395 B17280.137;47529 B17280.119;47426 B17280.138;47538 B17280.157;47650 B17280.139;47702 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2063319) 67108864, degreeTerms% "15226 1;15230 -1;30607 -1;34134 -1;34177 -1;36612 -1;37592 -1;41994 -1;42024 -1;42813 -1;37719 -1;42518 -1;42539 -1;43287 -1;42969 -1;46695 -1;46754 -1;47079 -1;40419 -1;45497 -1;45523 -1;46127 -1;42996 -1;46722 -1;46771 -1;47087 -1;43133 -1;47381 -1;47395 -1;47529 -1;43557 -1;47638 -1;47650 -1;47702 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15230 B17280.91;30607 B17280.140;34134 B17280.94;34177 B17280.125;36612 B17280.95;37592 B17280.141;41994 B17280.98;42024 B17280.127;42813 B17280.99;37719 B17280.142;42518 B17280.102;42539 B17280.129;43287 B17280.103;42969 B17280.143;46695 B17280.106;46754 B17280.131;47079 B17280.107;40419 B17280.144;45497 B17280.110;45523 B17280.133;46127 B17280.111;42996 B17280.145;46722 B17280.114;46771 B17280.135;47087 B17280.115;43133 B17280.146;47381 B17280.118;47395 B17280.137;47529 B17280.119;43557 B17280.147;47638 B17280.122;47650 B17280.139;47702 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-157495) 8388608, degreeTerms% "15226 1;15229 -1;30629 -1;34149 -1;34193 -1;36621 -1;37592 -1;41994 -1;42024 -1;42813 -1;40448 -1;45482 -1;45550 -1;46119 -1;42969 -1;46695 -1;46754 -1;47079 -1;37741 -1;42549 -1;42557 -1;43304 -1;42996 -1;46722 -1;46771 -1;47087 -1;43169 -1;47409 -1;47426 -1;47538 -1;43557 -1;47638 -1;47650 -1;47702 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15229 B17280.91;30629 B17280.148;34149 B17280.96;34193 B17280.126;36621 B17280.97;37592 B17280.141;41994 B17280.98;42024 B17280.127;42813 B17280.99;40448 B17280.149;45482 B17280.104;45550 B17280.130;46119 B17280.105;42969 B17280.143;46695 B17280.106;46754 B17280.131;47079 B17280.107;37741 B17280.150;42549 B17280.112;42557 B17280.158;43304 B17280.113;42996 B17280.145;46722 B17280.114;46771 B17280.135;47087 B17280.115;43169 B17280.151;47409 B17280.120;47426 B17280.138;47538 B17280.157;43557 B17280.147;47638 B17280.122;47650 B17280.139;47702 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1103095) 67108864, degreeTerms% "15226 1;15228 -1;36870 -1;39526 -1;39576 -1;41846 -1;37719 -1;42518 -1;42539 -1;43287 -1;40448 -1;45482 -1;45550 -1;46119 -1;42969 -1;46695 -1;46754 -1;47079 -1;40629 -1;46403 -1;46430 -1;47316 -1;43133 -1;47381 -1;47395 -1;47529 -1;43169 -1;47409 -1;47426 -1;47538 -1;43557 -1;47638 -1;47650 -1;47702 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15228 B17280.91;36870 B17280.152;39526 B17280.100;39576 B17280.128;41846 B17280.193;37719 B17280.142;42518 B17280.102;42539 B17280.129;43287 B17280.103;40448 B17280.149;45482 B17280.104;45550 B17280.130;46119 B17280.105;42969 B17280.143;46695 B17280.106;46754 B17280.131;47079 B17280.107;40629 B17280.165;46403 B17280.116;46430 B17280.136;47316 B17280.194;43133 B17280.146;47381 B17280.118;47395 B17280.137;47529 B17280.119;43169 B17280.151;47409 B17280.120;47426 B17280.138;47538 B17280.157;43557 B17280.147;47638 B17280.122;47650 B17280.139;47702 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1139017) 67108864, degreeTerms% "15226 1;15227 -1;36881 -1;39553 -1;39581 -1;41857 -1;40419 -1;45497 -1;45523 -1;46127 -1;37741 -1;42549 -1;42557 -1;43304 -1;42996 -1;46722 -1;46771 -1;47087 -1;40629 -1;46403 -1;46430 -1;47316 -1;43133 -1;47381 -1;47395 -1;47529 -1;43169 -1;47409 -1;47426 -1;47538 -1;43557 -1;47638 -1;47650 -1;47702 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15227 B17280.91;36881 B17280.154;39553 B17280.108;39581 B17280.132;41857 B17280.160;40419 B17280.144;45497 B17280.110;45523 B17280.133;46127 B17280.111;37741 B17280.150;42549 B17280.112;42557 B17280.158;43304 B17280.113;42996 B17280.145;46722 B17280.114;46771 B17280.135;47087 B17280.115;40629 B17280.165;46403 B17280.116;46430 B17280.136;47316 B17280.194;43133 B17280.146;47381 B17280.118;47395 B17280.137;47529 B17280.119;43169 B17280.151;47409 B17280.120;47426 B17280.138;47538 B17280.157;43557 B17280.147;47638 B17280.122;47650 B17280.139;47702 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-191651) 16777216, degreeTerms% "15233 1;15239 -1;27217 -1;30257 -1;34139 -1;36613 -1;34144 -1;36619 -1;41997 -1;42815 -1;39520 -1;41843 -1;42522 -1;43288 -1;45474 -1;46120 -1;46699 -1;47081 -1;39559 -1;41860 -1;45505 -1;46126 -1;42537 -1;43303 -1;46718 -1;47085 -1;46400 -1;47315 -1;47387 -1;47532 -1;47392 -1;47537 -1;47639 -1;47703 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15239 B17280.91;27217 B17280.92;30257 B17280.93;34139 B17280.94;36613 B17280.95;34144 B17280.96;36619 B17280.97;41997 B17280.98;42815 B17280.99;39520 B17280.100;41843 B17280.193;42522 B17280.102;43288 B17280.103;45474 B17280.104;46120 B17280.105;46699 B17280.106;47081 B17280.107;39559 B17280.108;41860 B17280.160;45505 B17280.110;46126 B17280.111;42537 B17280.173;43303 B17280.113;46718 B17280.114;47085 B17280.115;46400 B17280.116;47315 B17280.194;47387 B17280.118;47532 B17280.119;47392 B17280.176;47537 B17280.157;47639 B17280.122;47703 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-225797) 8388608, degreeTerms% "15233 1;15238 -1;27234 -1;30257 -1;34191 -1;36613 -1;34178 -1;36619 -1;42025 -1;42815 -1;39570 -1;41843 -1;42552 -1;43288 -1;45520 -1;46120 -1;46767 -1;47081 -1;39601 -1;41860 -1;45559 -1;46126 -1;42543 -1;43303 -1;46755 -1;47085 -1;46427 -1;47315 -1;47421 -1;47532 -1;47398 -1;47537 -1;47651 -1;47703 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15238 B17280.91;27234 B17280.124;30257 B17280.93;34191 B17280.125;36613 B17280.95;34178 B17280.126;36619 B17280.97;42025 B17280.178;42815 B17280.99;39570 B17280.128;41843 B17280.193;42552 B17280.129;43288 B17280.103;45520 B17280.130;46120 B17280.105;46767 B17280.131;47081 B17280.107;39601 B17280.132;41860 B17280.160;45559 B17280.133;46126 B17280.111;42543 B17280.158;43303 B17280.113;46755 B17280.135;47085 B17280.115;46427 B17280.136;47315 B17280.194;47421 B17280.137;47532 B17280.119;47398 B17280.159;47537 B17280.157;47651 B17280.139;47703 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-514621) 33554432, degreeTerms% "15233 1;15237 -1;30626 -1;34139 -1;34191 -1;36613 -1;37593 -1;41997 -1;42025 -1;42815 -1;37732 -1;42522 -1;42552 -1;43288 -1;42994 -1;46699 -1;46767 -1;47081 -1;40459 -1;45505 -1;45559 -1;46126 -1;42971 -1;46718 -1;46755 -1;47085 -1;43167 -1;47387 -1;47421 -1;47532 -1;43558 -1;47639 -1;47651 -1;47703 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15237 B17280.91;30626 B17280.140;34139 B17280.94;34191 B17280.125;36613 B17280.95;37593 B17280.196;41997 B17280.98;42025 B17280.178;42815 B17280.99;37732 B17280.142;42522 B17280.102;42552 B17280.129;43288 B17280.103;42994 B17280.143;46699 B17280.106;46767 B17280.131;47081 B17280.107;40459 B17280.144;45505 B17280.110;45559 B17280.133;46126 B17280.111;42971 B17280.145;46718 B17280.114;46755 B17280.135;47085 B17280.115;43167 B17280.146;47387 B17280.118;47421 B17280.137;47532 B17280.119;43558 B17280.192;47639 B17280.122;47651 B17280.139;47703 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1139253) 67108864, degreeTerms% "15233 1;15236 -1;30608 -1;34144 -1;34178 -1;36619 -1;37593 -1;41997 -1;42025 -1;42815 -1;40415 -1;45474 -1;45520 -1;46120 -1;42994 -1;46699 -1;46767 -1;47081 -1;37723 -1;42537 -1;42543 -1;43303 -1;42971 -1;46718 -1;46755 -1;47085 -1;43135 -1;47392 -1;47398 -1;47537 -1;43558 -1;47639 -1;47651 -1;47703 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15236 B17280.91;30608 B17280.148;34144 B17280.96;34178 B17280.126;36619 B17280.97;37593 B17280.196;41997 B17280.98;42025 B17280.178;42815 B17280.99;40415 B17280.149;45474 B17280.104;45520 B17280.130;46120 B17280.105;42994 B17280.143;46699 B17280.106;46767 B17280.131;47081 B17280.107;37723 B17280.150;42537 B17280.173;42543 B17280.158;43303 B17280.113;42971 B17280.145;46718 B17280.114;46755 B17280.135;47085 B17280.115;43135 B17280.151;47392 B17280.176;47398 B17280.159;47537 B17280.157;43558 B17280.192;47639 B17280.122;47651 B17280.139;47703 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-373721) 33554432, degreeTerms% "15233 1;15235 -1;36865 -1;39520 -1;39570 -1;41843 -1;37732 -1;42522 -1;42552 -1;43288 -1;40415 -1;45474 -1;45520 -1;46120 -1;42994 -1;46699 -1;46767 -1;47081 -1;40626 -1;46400 -1;46427 -1;47315 -1;43167 -1;47387 -1;47421 -1;47532 -1;43135 -1;47392 -1;47398 -1;47537 -1;43558 -1;47639 -1;47651 -1;47703 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15235 B17280.91;36865 B17280.152;39520 B17280.100;39570 B17280.128;41843 B17280.193;37732 B17280.142;42522 B17280.102;42552 B17280.129;43288 B17280.103;40415 B17280.149;45474 B17280.104;45520 B17280.130;46120 B17280.105;42994 B17280.143;46699 B17280.106;46767 B17280.131;47081 B17280.107;40626 B17280.153;46400 B17280.116;46427 B17280.136;47315 B17280.194;43167 B17280.146;47387 B17280.118;47421 B17280.137;47532 B17280.119;43135 B17280.151;47392 B17280.176;47398 B17280.159;47537 B17280.157;43558 B17280.192;47639 B17280.122;47651 B17280.139;47703 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1394869) 67108864, degreeTerms% "15233 1;15234 -1;36902 -1;39559 -1;39601 -1;41860 -1;40459 -1;45505 -1;45559 -1;46126 -1;37723 -1;42537 -1;42543 -1;43303 -1;42971 -1;46718 -1;46755 -1;47085 -1;40626 -1;46400 -1;46427 -1;47315 -1;43167 -1;47387 -1;47421 -1;47532 -1;43135 -1;47392 -1;47398 -1;47537 -1;43558 -1;47639 -1;47651 -1;47703 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15234 B17280.91;36902 B17280.154;39559 B17280.108;39601 B17280.132;41860 B17280.160;40459 B17280.144;45505 B17280.110;45559 B17280.133;46126 B17280.111;37723 B17280.150;42537 B17280.173;42543 B17280.158;43303 B17280.113;42971 B17280.145;46718 B17280.114;46755 B17280.135;47085 B17280.115;40626 B17280.153;46400 B17280.116;46427 B17280.136;47315 B17280.194;43167 B17280.146;47387 B17280.118;47421 B17280.137;47532 B17280.119;43135 B17280.151;47392 B17280.176;47398 B17280.159;47537 B17280.157;43558 B17280.192;47639 B17280.122;47651 B17280.139;47703 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1364235) 67108864, degreeTerms% "15240 1;15243 -1;27235 -1;30262 -1;34167 -2;36622 -2;42007 -1;42816 -1;39602 -2;41861 -2;42524 -2;43305 -2;45533 -2;46129 -2;46735 -2;47088 -2;46450 -1;47318 -1;47411 -2;47543 -2;47652 -1;47704 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15243 B17280.169;27235 B17280.92;30262 B17280.93;34167 B17280.94;36622 B17280.95;34167 B17280.96;36622 B17280.97;42007 B17280.98;42816 B17280.99;39602 B17280.100;41861 B17280.101;42524 B17280.167;43305 B17280.103;45533 B17280.104;46129 B17280.105;46735 B17280.106;47088 B17280.107;39602 B17280.108;41861 B17280.109;45533 B17280.110;46129 B17280.111;42524 B17280.173;43305 B17280.113;46735 B17280.114;47088 B17280.115;46450 B17280.116;47318 B17280.156;47411 B17280.168;47543 B17280.119;47411 B17280.176;47543 B17280.157;47652 B17280.122;47704 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1364235) 67108864, degreeTerms% "15240 1;15243 -1;27235 -1;30262 -1;34167 -2;36622 -2;42007 -1;42816 -1;39602 -2;41861 -2;42524 -2;43305 -2;45533 -2;46129 -2;46735 -2;47088 -2;46450 -1;47318 -1;47411 -2;47543 -2;47652 -1;47704 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (39763) 33554432, degreeTerms% "15240 1;15242 -1;30597 -1;34167 -2;36622 -1;37571 -1;42007 -2;42816 -1;37709 -1;42524 -2;43305 -1;42953 -2;46735 -4;47088 -2;40420 -1;45533 -2;46129 -1;43138 -1;47411 -2;47543 -1;43549 -1;47652 -2;47704 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15242 B17280.155;30597 B17280.140;34167 B17280.94;34167 B17280.125;36622 B17280.95;37571 B17280.141;42007 B17280.98;42007 B17280.127;42816 B17280.99;37709 B17280.142;42524 B17280.167;42524 B17280.129;43305 B17280.103;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B17280.107;40420 B17280.144;45533 B17280.110;45533 B17280.133;46129 B17280.111;42953 B17280.145;46735 B17280.114;46735 B17280.135;47088 B17280.115;43138 B17280.146;47411 B17280.168;47411 B17280.137;47543 B17280.119;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (39763) 33554432, degreeTerms% "15240 1;15242 -1;30597 -1;34167 -2;36622 -1;37571 -1;42007 -2;42816 -1;40420 -1;45533 -2;46129 -1;42953 -2;46735 -4;47088 -2;37709 -1;42524 -2;43305 -1;43138 -1;47411 -2;47543 -1;43549 -1;47652 -2;47704 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15242 B17280.155;30597 B17280.140;34167 B17280.94;34167 B17280.125;36622 B17280.95;37571 B17280.141;42007 B17280.98;42007 B17280.127;42816 B17280.99;37709 B17280.142;42524 B17280.167;42524 B17280.129;43305 B17280.103;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B17280.107;40420 B17280.144;45533 B17280.110;45533 B17280.133;46129 B17280.111;42953 B17280.145;46735 B17280.114;46735 B17280.135;47088 B17280.115;43138 B17280.146;47411 B17280.168;47411 B17280.137;47543 B17280.119;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-803) 67108864, degreeTerms% "15240 1;15241 -1;36896 -1;39602 -2;41861 -1;37709 -1;42524 -2;43305 -1;40420 -1;45533 -2;46129 -1;42953 -1;46735 -2;47088 -1;40650 -1;46450 -2;47318 -1;43138 -2;47411 -4;47543 -2;43549 -1;47652 -2;47704 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15241 B17280.155;36896 B17280.152;39602 B17280.100;39602 B17280.128;41861 B17280.101;37709 B17280.142;42524 B17280.167;42524 B17280.129;43305 B17280.103;40420 B17280.149;45533 B17280.104;45533 B17280.130;46129 B17280.105;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B17280.107;40650 B17280.153;46450 B17280.116;46450 B17280.136;47318 B17280.156;43138 B17280.146;47411 B17280.168;47411 B17280.137;47543 B17280.119;43138 B17280.151;47411 B17280.176;47411 B17280.159;47543 B17280.157;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-803) 67108864, degreeTerms% "15240 1;15241 -1;36896 -1;39602 -2;41861 -1;40420 -1;45533 -2;46129 -1;37709 -1;42524 -2;43305 -1;42953 -1;46735 -2;47088 -1;40650 -1;46450 -2;47318 -1;43138 -2;47411 -4;47543 -2;43549 -1;47652 -2;47704 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15241 B17280.155;36896 B17280.152;39602 B17280.100;39602 B17280.128;41861 B17280.101;37709 B17280.142;42524 B17280.167;42524 B17280.129;43305 B17280.103;40420 B17280.149;45533 B17280.104;45533 B17280.130;46129 B17280.105;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B17280.107;40650 B17280.153;46450 B17280.116;46450 B17280.136;47318 B17280.156;43138 B17280.146;47411 B17280.168;47411 B17280.137;47543 B17280.119;43138 B17280.151;47411 B17280.176;47411 B17280.159;47543 B17280.157;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-505547) 67108864, degreeTerms% "15244 1;15249 -1;27236 -1;30263 -1;34168 -1;36623 -1;34173 -1;36624 -1;42009 -1;42818 -1;39603 -1;41862 -1;42525 -1;43307 -1;45539 -1;46130 -1;46737 -1;47090 -1;39582 -1;41863 -1;45518 -1;46131 -1;42531 -1;43308 -1;46741 -1;47092 -1;46441 -1;47319 -1;47391 -1;47544 -1;47415 -1;47547 -1;47653 -1;47705 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15249 B17280.166;27236 B17280.92;30263 B17280.93;34168 B17280.94;36623 B17280.95;34173 B17280.96;36624 B17280.97;42009 B17280.98;42818 B17280.99;39603 B17280.100;41862 B17280.101;42525 B17280.167;43307 B17280.103;45539 B17280.104;46130 B17280.105;46737 B17280.106;47090 B17280.107;39582 B17280.108;41863 B17280.109;45518 B17280.110;46131 B17280.111;42531 B17280.173;43308 B17280.113;46741 B17280.114;47092 B17280.115;46441 B17280.162;47319 B17280.117;47391 B17280.168;47544 B17280.119;47415 B17280.176;47547 B17280.157;47653 B17280.122;47705 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-505547) 67108864, degreeTerms% "15244 1;15249 -1;27236 -1;30263 -1;34168 -1;36623 -1;34173 -1;36624 -1;42009 -1;42818 -1;39603 -1;41862 -1;42525 -1;43307 -1;45539 -1;46130 -1;46737 -1;47090 -1;39582 -1;41863 -1;45518 -1;46131 -1;42531 -1;43308 -1;46741 -1;47092 -1;46441 -1;47319 -1;47391 -1;47544 -1;47415 -1;47547 -1;47653 -1;47705 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows17456
end
