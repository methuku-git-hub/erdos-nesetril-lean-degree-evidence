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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17472
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-268575) 16777216, degreeTerms% "15307 1;15313 -1;27250 -1;30275 -1;34290 -1;36640 -1;34314 -1;36649 -1;42035 -1;42836 -1;39725 -1;41877 -1;42670 -1;43325 -1;45579 -1;46152 -1;46785 -1;47113 -1;39699 -1;41875 -1;45562 -1;46162 -1;42695 -1;43334 -1;46797 -1;47124 -1;46512 -1;47326 -1;47436 -1;47564 -1;47451 -1;47577 -1;47669 -1;47719 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15313 B17472.131;27250 B17472.74;30275 B17472.75;34290 B17472.76;36640 B17472.77;34314 B17472.78;36649 B17472.79;42035 B17472.158;42836 B17472.81;39725 B17472.82;41877 B17472.83;42670 B17472.84;43325 B17472.85;45579 B17472.86;46152 B17472.87;46785 B17472.150;47113 B17472.89;39699 B17472.90;41875 B17472.142;45562 B17472.151;46162 B17472.93;42695 B17472.94;43334 B17472.95;46797 B17472.155;47124 B17472.97;46512 B17472.145;47326 B17472.146;47436 B17472.152;47564 B17472.101;47451 B17472.156;47577 B17472.103;47669 B17472.104;47719 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-984151) 67108864, degreeTerms% "15307 1;15312 -1;27277 -1;30275 -1;34361 -1;36640 -1;34382 -1;36649 -1;42051 -1;42836 -1;39788 -1;41877 -1;42746 -1;43325 -1;45603 -1;46152 -1;46828 -1;47113 -1;39769 -1;41875 -1;45610 -1;46162 -1;42771 -1;43334 -1;46832 -1;47124 -1;46556 -1;47326 -1;47477 -1;47564 -1;47481 -1;47577 -1;47689 -1;47719 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15312 B17472.131;27277 B17472.134;30275 B17472.75;34361 B17472.108;36640 B17472.77;34382 B17472.135;36649 B17472.79;42051 B17472.110;42836 B17472.81;39788 B17472.124;41877 B17472.83;42746 B17472.112;43325 B17472.85;45603 B17472.126;46152 B17472.87;46828 B17472.114;47113 B17472.89;39769 B17472.136;41875 B17472.142;45610 B17472.116;46162 B17472.93;42771 B17472.137;43334 B17472.95;46832 B17472.118;47124 B17472.97;46556 B17472.148;47326 B17472.146;47477 B17472.120;47564 B17472.101;47481 B17472.130;47577 B17472.103;47689 B17472.122;47719 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-987555) 67108864, degreeTerms% "15307 1;15311 -1;31103 -1;34290 -1;34361 -1;36640 -1;39871 -1;42035 -1;42051 -1;42836 -1;40211 -1;42670 -1;42746 -1;43325 -1;46264 -1;46785 -1;46828 -1;47113 -1;44243 -1;45562 -1;45610 -1;46162 -1;46306 -1;46797 -1;46832 -1;47124 -1;46903 -1;47436 -1;47477 -1;47564 -1;47617 -1;47669 -1;47689 -1;47719 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15311 B17472.131;31103 B17472.107;34290 B17472.76;34361 B17472.108;36640 B17472.77;39871 B17472.109;42035 B17472.158;42051 B17472.110;42836 B17472.81;40211 B17472.111;42670 B17472.84;42746 B17472.112;43325 B17472.85;46264 B17472.113;46785 B17472.150;46828 B17472.114;47113 B17472.89;44243 B17472.115;45562 B17472.151;45610 B17472.116;46162 B17472.93;46306 B17472.117;46797 B17472.155;46832 B17472.118;47124 B17472.97;46903 B17472.119;47436 B17472.152;47477 B17472.120;47564 B17472.101;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-105633) 8388608, degreeTerms% "15307 1;15310 -1;31135 -1;34314 -1;34382 -1;36649 -1;39871 -1;42035 -1;42051 -1;42836 -1;44286 -1;45579 -1;45603 -1;46152 -1;46264 -1;46785 -1;46828 -1;47113 -1;40243 -1;42695 -1;42771 -1;43334 -1;46306 -1;46797 -1;46832 -1;47124 -1;46934 -1;47451 -1;47481 -1;47577 -1;47617 -1;47669 -1;47689 -1;47719 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15310 B17472.131;31135 B17472.138;34314 B17472.78;34382 B17472.135;36649 B17472.79;39871 B17472.109;42035 B17472.158;42051 B17472.110;42836 B17472.81;44286 B17472.125;45579 B17472.86;45603 B17472.126;46152 B17472.87;46264 B17472.113;46785 B17472.150;46828 B17472.114;47113 B17472.89;40243 B17472.139;42695 B17472.94;42771 B17472.137;43334 B17472.95;46306 B17472.117;46797 B17472.155;46832 B17472.118;47124 B17472.97;46934 B17472.129;47451 B17472.156;47481 B17472.130;47577 B17472.103;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1073415) 67108864, degreeTerms% "15307 1;15309 -1;37960 -1;39725 -1;39788 -1;41877 -1;40211 -1;42670 -1;42746 -1;43325 -1;44286 -1;45579 -1;45603 -1;46152 -1;46264 -1;46785 -1;46828 -1;47113 -1;44608 -1;46512 -1;46556 -1;47326 -1;46903 -1;47436 -1;47477 -1;47564 -1;46934 -1;47451 -1;47481 -1;47577 -1;47617 -1;47669 -1;47689 -1;47719 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15309 B17472.131;37960 B17472.123;39725 B17472.82;39788 B17472.124;41877 B17472.83;40211 B17472.111;42670 B17472.84;42746 B17472.112;43325 B17472.85;44286 B17472.125;45579 B17472.86;45603 B17472.126;46152 B17472.87;46264 B17472.113;46785 B17472.150;46828 B17472.114;47113 B17472.89;44608 B17472.147;46512 B17472.145;46556 B17472.148;47326 B17472.146;46903 B17472.119;47436 B17472.152;47477 B17472.120;47564 B17472.101;46934 B17472.129;47451 B17472.156;47481 B17472.130;47577 B17472.103;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-43599) 4194304, degreeTerms% "15307 1;15308 -1;37930 -1;39699 -1;39769 -1;41875 -1;44243 -1;45562 -1;45610 -1;46162 -1;40243 -1;42695 -1;42771 -1;43334 -1;46306 -1;46797 -1;46832 -1;47124 -1;44608 -1;46512 -1;46556 -1;47326 -1;46903 -1;47436 -1;47477 -1;47564 -1;46934 -1;47451 -1;47481 -1;47577 -1;47617 -1;47669 -1;47689 -1;47719 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15308 B17472.131;37930 B17472.140;39699 B17472.90;39769 B17472.136;41875 B17472.142;44243 B17472.115;45562 B17472.151;45610 B17472.116;46162 B17472.93;40243 B17472.139;42695 B17472.94;42771 B17472.137;43334 B17472.95;46306 B17472.117;46797 B17472.155;46832 B17472.118;47124 B17472.97;44608 B17472.147;46512 B17472.145;46556 B17472.148;47326 B17472.146;46903 B17472.119;47436 B17472.152;47477 B17472.120;47564 B17472.101;46934 B17472.129;47451 B17472.156;47481 B17472.130;47577 B17472.103;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1054461) 67108864, degreeTerms% "15314 1;15319 -1;27252 -1;30277 -1;34292 -1;36641 -1;34321 -1;36651 -1;42036 -1;42837 -1;39730 -1;41878 -1;42671 -1;43326 -1;45580 -1;46153 -1;46786 -1;47114 -1;39742 -1;41889 -1;45568 -1;46164 -1;42715 -1;43345 -1;46800 -1;47126 -1;46540 -1;47327 -1;47438 -1;47565 -1;47466 -1;47579 -1;47670 -1;47720 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15319 B17472.144;27252 B17472.74;30277 B17472.75;34292 B17472.76;36641 B17472.77;34321 B17472.78;36651 B17472.79;42036 B17472.149;42837 B17472.81;39730 B17472.82;41878 B17472.83;42671 B17472.84;43326 B17472.85;45580 B17472.86;46153 B17472.87;46786 B17472.150;47114 B17472.89;39742 B17472.90;41889 B17472.91;45568 B17472.151;46164 B17472.93;42715 B17472.94;43345 B17472.95;46800 B17472.96;47126 B17472.97;46540 B17472.98;47327 B17472.132;47438 B17472.152;47565 B17472.101;47466 B17472.102;47579 B17472.133;47670 B17472.104;47720 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1054461) 67108864, degreeTerms% "15314 1;15319 -1;27252 -1;30277 -1;34292 -1;36641 -1;34321 -1;36651 -1;42036 -1;42837 -1;39730 -1;41878 -1;42671 -1;43326 -1;45580 -1;46153 -1;46786 -1;47114 -1;39742 -1;41889 -1;45568 -1;46164 -1;42715 -1;43345 -1;46800 -1;47126 -1;46540 -1;47327 -1;47438 -1;47565 -1;47466 -1;47579 -1;47670 -1;47720 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-167409) 8388608, degreeTerms% "15314 1;15318 -1;31096 -1;34292 -2;36641 -1;39862 -1;42036 -2;42837 -1;40201 -1;42671 -2;43326 -1;46257 -1;46786 -2;47114 -1;44240 -1;45568 -2;46164 -1;46308 -1;46800 -2;47126 -1;46896 -1;47438 -2;47565 -1;47618 -1;47670 -2;47720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15318 B17472.131;31096 B17472.107;34292 B17472.76;34292 B17472.108;36641 B17472.77;39862 B17472.109;42036 B17472.149;42036 B17472.159;42837 B17472.81;40201 B17472.111;42671 B17472.84;42671 B17472.112;43326 B17472.85;46257 B17472.113;46786 B17472.150;46786 B17472.160;47114 B17472.89;44240 B17472.115;45568 B17472.151;45568 B17472.161;46164 B17472.93;46308 B17472.117;46800 B17472.96;46800 B17472.118;47126 B17472.97;46896 B17472.119;47438 B17472.152;47438 B17472.162;47565 B17472.101;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1455299) 67108864, degreeTerms% "15314 1;15317 -1;31137 -1;34321 -2;36651 -1;39862 -1;42036 -2;42837 -1;44287 -1;45580 -2;46153 -1;46257 -1;46786 -2;47114 -1;40261 -1;42715 -2;43345 -1;46308 -1;46800 -2;47126 -1;46959 -1;47466 -2;47579 -1;47618 -1;47670 -2;47720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15317 B17472.131;31137 B17472.138;34321 B17472.78;34321 B17472.135;36651 B17472.79;39862 B17472.109;42036 B17472.149;42036 B17472.159;42837 B17472.81;44287 B17472.125;45580 B17472.86;45580 B17472.126;46153 B17472.87;46257 B17472.113;46786 B17472.150;46786 B17472.160;47114 B17472.89;40261 B17472.139;42715 B17472.94;42715 B17472.137;43345 B17472.95;46308 B17472.117;46800 B17472.96;46800 B17472.118;47126 B17472.97;46959 B17472.129;47466 B17472.102;47466 B17472.130;47579 B17472.133;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1411287) 67108864, degreeTerms% "15314 1;15316 -1;37961 -1;39730 -2;41878 -1;40201 -1;42671 -2;43326 -1;44287 -1;45580 -2;46153 -1;46257 -1;46786 -2;47114 -1;44631 -1;46540 -2;47327 -1;46896 -1;47438 -2;47565 -1;46959 -1;47466 -2;47579 -1;47618 -1;47670 -2;47720 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15316 B17472.131;37961 B17472.123;39730 B17472.82;39730 B17472.124;41878 B17472.83;40201 B17472.111;42671 B17472.84;42671 B17472.112;43326 B17472.85;44287 B17472.125;45580 B17472.86;45580 B17472.126;46153 B17472.87;46257 B17472.113;46786 B17472.150;46786 B17472.160;47114 B17472.89;44631 B17472.127;46540 B17472.98;46540 B17472.128;47327 B17472.132;46896 B17472.119;47438 B17472.152;47438 B17472.162;47565 B17472.101;46959 B17472.129;47466 B17472.102;47466 B17472.130;47579 B17472.133;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-22491) 1048576, degreeTerms% "15314 1;15315 -1;37968 -1;39742 -2;41889 -1;44240 -1;45568 -2;46164 -1;40261 -1;42715 -2;43345 -1;46308 -1;46800 -2;47126 -1;44631 -1;46540 -2;47327 -1;46896 -1;47438 -2;47565 -1;46959 -1;47466 -2;47579 -1;47618 -1;47670 -2;47720 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15315 B17472.131;37968 B17472.140;39742 B17472.90;39742 B17472.136;41889 B17472.91;44240 B17472.115;45568 B17472.151;45568 B17472.161;46164 B17472.93;40261 B17472.139;42715 B17472.94;42715 B17472.137;43345 B17472.95;46308 B17472.117;46800 B17472.96;46800 B17472.118;47126 B17472.97;44631 B17472.127;46540 B17472.98;46540 B17472.128;47327 B17472.132;46896 B17472.119;47438 B17472.152;47438 B17472.162;47565 B17472.101;46959 B17472.129;47466 B17472.102;47466 B17472.130;47579 B17472.133;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-680729) 67108864, degreeTerms% "15320 1;15323 -1;27253 -1;30278 -1;34296 -1;36642 -2;34317 -1;42038 -1;42838 -1;39731 -1;41880 -2;42676 -1;43328 -2;45581 -1;46154 -2;46790 -1;47115 -2;39741 -1;45573 -1;42710 -1;46799 -1;46541 -1;47329 -1;47444 -1;47568 -2;47464 -1;47671 -1;47721 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15323 B17472.73;27253 B17472.74;30278 B17472.75;34296 B17472.76;36642 B17472.77;34317 B17472.78;36642 B17472.163;42038 B17472.149;42838 B17472.81;39731 B17472.82;41880 B17472.83;42676 B17472.84;43328 B17472.85;45581 B17472.86;46154 B17472.87;46790 B17472.150;47115 B17472.89;39741 B17472.90;41880 B17472.164;45573 B17472.151;46154 B17472.165;42710 B17472.94;43328 B17472.166;46799 B17472.96;47115 B17472.167;46541 B17472.98;47329 B17472.143;47444 B17472.152;47568 B17472.101;47464 B17472.102;47568 B17472.168;47671 B17472.104;47721 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-680729) 67108864, degreeTerms% "15320 1;15323 -1;27253 -1;30278 -1;34317 -1;36642 -2;34296 -1;42038 -1;42838 -1;39741 -1;41880 -2;42710 -1;43328 -2;45573 -1;46154 -2;46799 -1;47115 -2;39731 -1;45581 -1;42676 -1;46790 -1;46541 -1;47329 -1;47464 -1;47568 -2;47444 -1;47671 -1;47721 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15323 B17472.73;27253 B17472.74;30278 B17472.75;34296 B17472.76;36642 B17472.77;34317 B17472.78;36642 B17472.163;42038 B17472.149;42838 B17472.81;39731 B17472.82;41880 B17472.83;42676 B17472.84;43328 B17472.85;45581 B17472.86;46154 B17472.87;46790 B17472.150;47115 B17472.89;39741 B17472.90;41880 B17472.164;45573 B17472.151;46154 B17472.165;42710 B17472.94;43328 B17472.166;46799 B17472.96;47115 B17472.167;46541 B17472.98;47329 B17472.143;47444 B17472.152;47568 B17472.101;47464 B17472.102;47568 B17472.168;47671 B17472.104;47721 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-143551) 67108864, degreeTerms% "15320 1;15322 -1;31104 -1;34296 -1;34317 -1;36642 -1;39866 -1;42038 -2;42838 -1;40212 -1;42676 -1;42710 -1;43328 -1;46265 -2;46790 -2;46799 -2;47115 -2;44249 -1;45573 -1;45581 -1;46154 -1;46908 -1;47444 -1;47464 -1;47568 -1;47619 -1;47671 -2;47721 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15322 B17472.73;31104 B17472.107;34296 B17472.76;34317 B17472.108;36642 B17472.77;39866 B17472.109;42038 B17472.149;42038 B17472.169;42838 B17472.81;40212 B17472.111;42676 B17472.84;42710 B17472.112;43328 B17472.85;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;44249 B17472.115;45573 B17472.151;45581 B17472.116;46154 B17472.165;46265 B17472.170;46799 B17472.96;46790 B17472.171;47115 B17472.167;46908 B17472.119;47444 B17472.152;47464 B17472.120;47568 B17472.101;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-143551) 67108864, degreeTerms% "15320 1;15322 -1;31104 -1;34317 -1;34296 -1;36642 -1;39866 -1;42038 -2;42838 -1;44249 -1;45581 -1;45573 -1;46154 -1;46265 -2;46790 -2;46799 -2;47115 -2;40212 -1;42710 -1;42676 -1;43328 -1;46908 -1;47464 -1;47444 -1;47568 -1;47619 -1;47671 -2;47721 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15322 B17472.73;31104 B17472.107;34296 B17472.76;34317 B17472.108;36642 B17472.77;39866 B17472.109;42038 B17472.149;42038 B17472.169;42838 B17472.81;40212 B17472.111;42676 B17472.84;42710 B17472.112;43328 B17472.85;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;44249 B17472.115;45573 B17472.151;45581 B17472.116;46154 B17472.165;46265 B17472.170;46799 B17472.96;46790 B17472.171;47115 B17472.167;46908 B17472.119;47444 B17472.152;47464 B17472.120;47568 B17472.101;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-671107) 67108864, degreeTerms% "15320 1;15321 -1;37962 -1;39731 -1;39741 -1;41880 -1;40212 -1;42676 -1;42710 -1;43328 -1;44249 -1;45581 -1;45573 -1;46154 -1;46265 -1;46790 -1;46799 -1;47115 -1;44632 -1;46541 -2;47329 -1;46908 -2;47444 -2;47464 -2;47568 -2;47619 -1;47671 -2;47721 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15321 B17472.73;37962 B17472.123;39731 B17472.82;39741 B17472.124;41880 B17472.83;40212 B17472.111;42676 B17472.84;42710 B17472.112;43328 B17472.85;44249 B17472.173;45581 B17472.86;45573 B17472.174;46154 B17472.87;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;44632 B17472.127;46541 B17472.98;46541 B17472.148;47329 B17472.143;46908 B17472.119;47444 B17472.152;47464 B17472.120;47568 B17472.101;46908 B17472.175;47464 B17472.102;47444 B17472.176;47568 B17472.168;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-671107) 67108864, degreeTerms% "15320 1;15321 -1;37962 -1;39741 -1;39731 -1;41880 -1;44249 -1;45573 -1;45581 -1;46154 -1;40212 -1;42710 -1;42676 -1;43328 -1;46265 -1;46799 -1;46790 -1;47115 -1;44632 -1;46541 -2;47329 -1;46908 -2;47444 -2;47464 -2;47568 -2;47619 -1;47671 -2;47721 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15321 B17472.73;37962 B17472.123;39731 B17472.82;39741 B17472.124;41880 B17472.83;40212 B17472.111;42676 B17472.84;42710 B17472.112;43328 B17472.85;44249 B17472.173;45581 B17472.86;45573 B17472.174;46154 B17472.87;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;44632 B17472.127;46541 B17472.98;46541 B17472.148;47329 B17472.143;46908 B17472.119;47444 B17472.152;47464 B17472.120;47568 B17472.101;46908 B17472.175;47464 B17472.102;47444 B17472.176;47568 B17472.168;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1034823) 67108864, degreeTerms% "15324 1;15330 -1;27254 -1;30279 -1;34297 -1;36643 -1;34323 -1;36653 -1;42039 -1;42840 -1;39727 -1;41879 -1;42675 -1;43327 -1;45582 -1;46155 -1;46791 -1;47116 -1;39743 -1;41890 -1;45574 -1;46166 -1;42716 -1;43347 -1;46802 -1;47129 -1;46534 -1;47328 -1;47442 -1;47567 -1;47467 -1;47581 -1;47672 -1;47722 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15330 B17472.131;27254 B17472.74;30279 B17472.75;34297 B17472.76;36643 B17472.77;34323 B17472.78;36653 B17472.79;42039 B17472.149;42840 B17472.81;39727 B17472.82;41879 B17472.83;42675 B17472.84;43327 B17472.85;45582 B17472.86;46155 B17472.87;46791 B17472.150;47116 B17472.89;39743 B17472.90;41890 B17472.142;45574 B17472.151;46166 B17472.93;42716 B17472.94;43347 B17472.95;46802 B17472.96;47129 B17472.97;46534 B17472.98;47328 B17472.132;47442 B17472.152;47567 B17472.101;47467 B17472.102;47581 B17472.133;47672 B17472.104;47722 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-711127) 33554432, degreeTerms% "15324 1;15329 -1;27262 -1;30279 -1;34328 -1;36643 -1;34342 -1;36653 -1;42043 -1;42840 -1;39705 -1;41879 -1;42698 -1;43327 -1;45586 -1;46155 -1;46808 -1;47116 -1;39752 -1;41890 -1;45592 -1;46166 -1;42736 -1;43347 -1;46820 -1;47129 -1;46520 -1;47328 -1;47452 -1;47567 -1;47470 -1;47581 -1;47679 -1;47722 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15329 B17472.131;27262 B17472.134;30279 B17472.75;34328 B17472.108;36643 B17472.77;34342 B17472.135;36653 B17472.79;42043 B17472.159;42840 B17472.81;39705 B17472.124;41879 B17472.83;42698 B17472.112;43327 B17472.85;45586 B17472.174;46155 B17472.87;46808 B17472.160;47116 B17472.89;39752 B17472.136;41890 B17472.142;45592 B17472.161;46166 B17472.93;42736 B17472.137;43347 B17472.95;46820 B17472.118;47129 B17472.97;46520 B17472.128;47328 B17472.132;47452 B17472.162;47567 B17472.101;47470 B17472.176;47581 B17472.133;47679 B17472.122;47722 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-226531) 16777216, degreeTerms% "15324 1;15328 -1;31105 -1;34297 -1;34328 -1;36643 -1;39872 -1;42039 -1;42043 -1;42840 -1;40206 -1;42675 -1;42698 -1;43327 -1;46266 -1;46791 -1;46808 -1;47116 -1;44250 -1;45574 -1;45592 -1;46166 -1;46310 -1;46802 -1;46820 -1;47129 -1;46900 -1;47442 -1;47452 -1;47567 -1;47620 -1;47672 -1;47679 -1;47722 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15328 B17472.131;31105 B17472.107;34297 B17472.76;34328 B17472.108;36643 B17472.77;39872 B17472.109;42039 B17472.149;42043 B17472.159;42840 B17472.81;40206 B17472.111;42675 B17472.84;42698 B17472.112;43327 B17472.85;46266 B17472.113;46791 B17472.150;46808 B17472.160;47116 B17472.89;44250 B17472.115;45574 B17472.151;45592 B17472.161;46166 B17472.93;46310 B17472.117;46802 B17472.96;46820 B17472.118;47129 B17472.97;46900 B17472.119;47442 B17472.152;47452 B17472.162;47567 B17472.101;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1086523) 33554432, degreeTerms% "15324 1;15327 -1;31139 -1;34323 -1;34342 -1;36653 -1;39872 -1;42039 -1;42043 -1;42840 -1;44273 -1;45582 -1;45586 -1;46155 -1;46266 -1;46791 -1;46808 -1;47116 -1;40262 -1;42716 -1;42736 -1;43347 -1;46310 -1;46802 -1;46820 -1;47129 -1;46952 -1;47467 -1;47470 -1;47581 -1;47620 -1;47672 -1;47679 -1;47722 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15327 B17472.131;31139 B17472.138;34323 B17472.78;34342 B17472.135;36653 B17472.79;39872 B17472.109;42039 B17472.149;42043 B17472.159;42840 B17472.81;44273 B17472.173;45582 B17472.86;45586 B17472.174;46155 B17472.87;46266 B17472.113;46791 B17472.150;46808 B17472.160;47116 B17472.89;40262 B17472.139;42716 B17472.94;42736 B17472.137;43347 B17472.95;46310 B17472.117;46802 B17472.96;46820 B17472.118;47129 B17472.97;46952 B17472.175;47467 B17472.102;47470 B17472.176;47581 B17472.133;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-709171) 33554432, degreeTerms% "15324 1;15326 -1;37932 -1;39727 -1;39705 -1;41879 -1;40206 -1;42675 -1;42698 -1;43327 -1;44273 -1;45582 -1;45586 -1;46155 -1;46266 -1;46791 -1;46808 -1;47116 -1;44609 -1;46534 -1;46520 -1;47328 -1;46900 -1;47442 -1;47452 -1;47567 -1;46952 -1;47467 -1;47470 -1;47581 -1;47620 -1;47672 -1;47679 -1;47722 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15326 B17472.131;37932 B17472.177;39727 B17472.82;39705 B17472.124;41879 B17472.83;40206 B17472.111;42675 B17472.84;42698 B17472.112;43327 B17472.85;44273 B17472.173;45582 B17472.86;45586 B17472.174;46155 B17472.87;46266 B17472.113;46791 B17472.150;46808 B17472.160;47116 B17472.89;44609 B17472.178;46534 B17472.98;46520 B17472.128;47328 B17472.132;46900 B17472.119;47442 B17472.152;47452 B17472.162;47567 B17472.101;46952 B17472.175;47467 B17472.102;47470 B17472.176;47581 B17472.133;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-430157) 16777216, degreeTerms% "15324 1;15325 -1;37969 -1;39743 -1;39752 -1;41890 -1;44250 -1;45574 -1;45592 -1;46166 -1;40262 -1;42716 -1;42736 -1;43347 -1;46310 -1;46802 -1;46820 -1;47129 -1;44609 -1;46534 -1;46520 -1;47328 -1;46900 -1;47442 -1;47452 -1;47567 -1;46952 -1;47467 -1;47470 -1;47581 -1;47620 -1;47672 -1;47679 -1;47722 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15325 B17472.131;37969 B17472.140;39743 B17472.90;39752 B17472.136;41890 B17472.142;44250 B17472.115;45574 B17472.151;45592 B17472.161;46166 B17472.93;40262 B17472.139;42716 B17472.94;42736 B17472.137;43347 B17472.95;46310 B17472.117;46802 B17472.96;46820 B17472.118;47129 B17472.97;44609 B17472.178;46534 B17472.98;46520 B17472.128;47328 B17472.132;46900 B17472.119;47442 B17472.152;47452 B17472.162;47567 B17472.101;46952 B17472.175;47467 B17472.102;47470 B17472.176;47581 B17472.133;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-406407) 33554432, degreeTerms% "15331 1;15337 -1;27255 -1;30280 -1;34298 -1;36644 -1;34322 -1;36652 -1;42040 -1;42841 -1;39732 -1;41882 -1;42677 -1;43329 -1;45583 -1;46156 -1;46792 -1;47117 -1;39738 -1;41880 -1;45571 -1;46165 -1;42714 -1;43337 -1;46801 -1;47128 -1;46537 -1;47329 -1;47443 -1;47569 -1;47465 -1;47580 -1;47673 -1;47723 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15337 B17472.131;27255 B17472.74;30280 B17472.75;34298 B17472.76;36644 B17472.77;34322 B17472.78;36652 B17472.79;42040 B17472.149;42841 B17472.81;39732 B17472.82;41882 B17472.83;42677 B17472.84;43329 B17472.85;45583 B17472.86;46156 B17472.87;46792 B17472.150;47117 B17472.89;39738 B17472.90;41880 B17472.179;45571 B17472.151;46165 B17472.93;42714 B17472.94;43337 B17472.166;46801 B17472.96;47128 B17472.97;46537 B17472.98;47329 B17472.132;47443 B17472.152;47569 B17472.101;47465 B17472.102;47580 B17472.133;47673 B17472.104;47723 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1616057) 67108864, degreeTerms% "15331 1;15336 -1;27263 -1;30280 -1;34338 -1;36644 -1;34332 -1;36652 -1;42045 -1;42841 -1;39751 -1;41882 -1;42731 -1;43329 -1;45597 -1;46156 -1;46819 -1;47117 -1;39706 -1;41880 -1;45581 -1;46165 -1;42703 -1;43337 -1;46812 -1;47128 -1;46521 -1;47329 -1;47464 -1;47569 -1;47458 -1;47580 -1;47680 -1;47723 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15336 B17472.131;27263 B17472.180;30280 B17472.75;34338 B17472.108;36644 B17472.77;34332 B17472.135;36652 B17472.79;42045 B17472.169;42841 B17472.81;39751 B17472.124;41882 B17472.83;42731 B17472.112;43329 B17472.85;45597 B17472.174;46156 B17472.87;46819 B17472.114;47117 B17472.89;39706 B17472.136;41880 B17472.179;45581 B17472.161;46165 B17472.93;42703 B17472.137;43337 B17472.166;46812 B17472.171;47128 B17472.97;46521 B17472.148;47329 B17472.132;47464 B17472.162;47569 B17472.101;47458 B17472.176;47580 B17472.133;47680 B17472.172;47723 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-874897) 67108864, degreeTerms% "15331 1;15335 -1;31106 -1;34298 -1;34338 -1;36644 -1;39873 -1;42040 -1;42045 -1;42841 -1;40213 -1;42677 -1;42731 -1;43329 -1;46267 -1;46792 -1;46819 -1;47117 -1;44244 -1;45571 -1;45581 -1;46165 -1;46309 -1;46801 -1;46812 -1;47128 -1;46904 -1;47443 -1;47464 -1;47569 -1;47621 -1;47673 -1;47680 -1;47723 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15335 B17472.131;31106 B17472.107;34298 B17472.76;34338 B17472.108;36644 B17472.77;39873 B17472.109;42040 B17472.149;42045 B17472.169;42841 B17472.81;40213 B17472.111;42677 B17472.84;42731 B17472.112;43329 B17472.85;46267 B17472.113;46792 B17472.150;46819 B17472.114;47117 B17472.89;44244 B17472.115;45571 B17472.151;45581 B17472.161;46165 B17472.93;46309 B17472.117;46801 B17472.96;46812 B17472.171;47128 B17472.97;46904 B17472.119;47443 B17472.152;47464 B17472.162;47569 B17472.101;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-726765) 33554432, degreeTerms% "15331 1;15334 -1;31138 -1;34322 -1;34332 -1;36652 -1;39873 -1;42040 -1;42045 -1;42841 -1;44288 -1;45583 -1;45597 -1;46156 -1;46267 -1;46792 -1;46819 -1;47117 -1;40245 -1;42714 -1;42703 -1;43337 -1;46309 -1;46801 -1;46812 -1;47128 -1;46935 -1;47465 -1;47458 -1;47580 -1;47621 -1;47673 -1;47680 -1;47723 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15334 B17472.131;31138 B17472.138;34322 B17472.78;34332 B17472.135;36652 B17472.79;39873 B17472.109;42040 B17472.149;42045 B17472.169;42841 B17472.81;44288 B17472.125;45583 B17472.86;45597 B17472.174;46156 B17472.87;46267 B17472.113;46792 B17472.150;46819 B17472.114;47117 B17472.89;40245 B17472.181;42714 B17472.94;42703 B17472.137;43337 B17472.166;46309 B17472.117;46801 B17472.96;46812 B17472.171;47128 B17472.97;46935 B17472.175;47465 B17472.102;47458 B17472.176;47580 B17472.133;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-399875) 33554432, degreeTerms% "15331 1;15333 -1;37963 -1;39732 -1;39751 -1;41882 -1;40213 -1;42677 -1;42731 -1;43329 -1;44288 -1;45583 -1;45597 -1;46156 -1;46267 -1;46792 -1;46819 -1;47117 -1;44610 -1;46537 -1;46521 -1;47329 -1;46904 -1;47443 -1;47464 -1;47569 -1;46935 -1;47465 -1;47458 -1;47580 -1;47621 -1;47673 -1;47680 -1;47723 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15333 B17472.131;37963 B17472.123;39732 B17472.82;39751 B17472.124;41882 B17472.83;40213 B17472.111;42677 B17472.84;42731 B17472.112;43329 B17472.85;44288 B17472.125;45583 B17472.86;45597 B17472.174;46156 B17472.87;46267 B17472.113;46792 B17472.150;46819 B17472.114;47117 B17472.89;44610 B17472.182;46537 B17472.98;46521 B17472.148;47329 B17472.132;46904 B17472.119;47443 B17472.152;47464 B17472.162;47569 B17472.101;46935 B17472.175;47465 B17472.102;47458 B17472.176;47580 B17472.133;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-290295) 16777216, degreeTerms% "15331 1;15332 -1;37933 -1;39738 -1;39706 -1;41880 -1;44244 -1;45571 -1;45581 -1;46165 -1;40245 -1;42714 -1;42703 -1;43337 -1;46309 -1;46801 -1;46812 -1;47128 -1;44610 -1;46537 -1;46521 -1;47329 -1;46904 -1;47443 -1;47464 -1;47569 -1;46935 -1;47465 -1;47458 -1;47580 -1;47621 -1;47673 -1;47680 -1;47723 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15332 B17472.131;37933 B17472.183;39738 B17472.90;39706 B17472.136;41880 B17472.179;44244 B17472.115;45571 B17472.151;45581 B17472.161;46165 B17472.93;40245 B17472.181;42714 B17472.94;42703 B17472.137;43337 B17472.166;46309 B17472.117;46801 B17472.96;46812 B17472.171;47128 B17472.97;44610 B17472.182;46537 B17472.98;46521 B17472.148;47329 B17472.132;46904 B17472.119;47443 B17472.152;47464 B17472.162;47569 B17472.101;46935 B17472.175;47465 B17472.102;47458 B17472.176;47580 B17472.133;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1643875) 67108864, degreeTerms% "15338 1;15344 -1;27256 -1;30282 -1;34293 -1;36645 -1;34318 -1;36654 -1;42036 -1;42842 -1;39733 -1;41883 -1;42672 -1;43330 -1;45584 -1;46157 -1;46787 -1;47118 -1;39744 -1;41891 -1;45569 -1;46167 -1;42711 -1;43348 -1;46800 -1;47130 -1;46542 -1;47330 -1;47441 -1;47571 -1;47469 -1;47585 -1;47674 -1;47724 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15344 B17472.131;27256 B17472.74;30282 B17472.75;34293 B17472.76;36645 B17472.77;34318 B17472.78;36654 B17472.79;42036 B17472.158;42842 B17472.81;39733 B17472.82;41883 B17472.83;42672 B17472.84;43330 B17472.85;45584 B17472.86;46157 B17472.87;46787 B17472.150;47118 B17472.89;39744 B17472.90;41891 B17472.91;45569 B17472.151;46167 B17472.93;42711 B17472.94;43348 B17472.95;46800 B17472.155;47130 B17472.97;46542 B17472.98;47330 B17472.143;47441 B17472.152;47571 B17472.101;47469 B17472.102;47585 B17472.133;47674 B17472.104;47724 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-421535) 16777216, degreeTerms% "15338 1;15343 -1;27278 -1;30282 -1;34356 -1;36645 -1;34366 -1;36654 -1;42049 -1;42842 -1;39789 -1;41883 -1;42741 -1;43330 -1;45604 -1;46157 -1;46826 -1;47118 -1;39793 -1;41891 -1;45610 -1;46167 -1;42753 -1;43348 -1;46834 -1;47130 -1;46572 -1;47330 -1;47477 -1;47571 -1;47491 -1;47585 -1;47694 -1;47724 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15343 B17472.131;27278 B17472.134;30282 B17472.75;34356 B17472.108;36645 B17472.77;34366 B17472.135;36654 B17472.79;42049 B17472.159;42842 B17472.81;39789 B17472.124;41883 B17472.83;42741 B17472.112;43330 B17472.85;45604 B17472.126;46157 B17472.87;46826 B17472.160;47118 B17472.89;39793 B17472.136;41891 B17472.91;45610 B17472.161;46167 B17472.93;42753 B17472.137;43348 B17472.95;46834 B17472.118;47130 B17472.97;46572 B17472.128;47330 B17472.143;47477 B17472.162;47571 B17472.101;47491 B17472.130;47585 B17472.133;47694 B17472.122;47724 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1609071) 67108864, degreeTerms% "15338 1;15342 -1;31097 -1;34293 -1;34356 -1;36645 -1;39856 -1;42036 -1;42049 -1;42842 -1;40202 -1;42672 -1;42741 -1;43330 -1;46258 -1;46787 -1;46826 -1;47118 -1;44241 -1;45569 -1;45610 -1;46167 -1;46275 -1;46800 -1;46834 -1;47130 -1;46897 -1;47441 -1;47477 -1;47571 -1;47626 -1;47674 -1;47694 -1;47724 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15342 B17472.131;31097 B17472.107;34293 B17472.76;34356 B17472.108;36645 B17472.77;39856 B17472.109;42036 B17472.158;42049 B17472.159;42842 B17472.81;40202 B17472.111;42672 B17472.84;42741 B17472.112;43330 B17472.85;46258 B17472.113;46787 B17472.150;46826 B17472.160;47118 B17472.89;44241 B17472.115;45569 B17472.151;45610 B17472.161;46167 B17472.93;46275 B17472.117;46800 B17472.155;46834 B17472.118;47130 B17472.97;46897 B17472.119;47441 B17472.152;47477 B17472.162;47571 B17472.101;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-786673) 33554432, degreeTerms% "15338 1;15341 -1;31112 -1;34318 -1;34366 -1;36654 -1;39856 -1;42036 -1;42049 -1;42842 -1;44257 -1;45584 -1;45604 -1;46157 -1;46258 -1;46787 -1;46826 -1;47118 -1;40221 -1;42711 -1;42753 -1;43348 -1;46275 -1;46800 -1;46834 -1;47130 -1;46917 -1;47469 -1;47491 -1;47585 -1;47626 -1;47674 -1;47694 -1;47724 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15341 B17472.131;31112 B17472.138;34318 B17472.78;34366 B17472.135;36654 B17472.79;39856 B17472.109;42036 B17472.158;42049 B17472.159;42842 B17472.81;44257 B17472.125;45584 B17472.86;45604 B17472.126;46157 B17472.87;46258 B17472.113;46787 B17472.150;46826 B17472.160;47118 B17472.89;40221 B17472.139;42711 B17472.94;42753 B17472.137;43348 B17472.95;46275 B17472.117;46800 B17472.155;46834 B17472.118;47130 B17472.97;46917 B17472.129;47469 B17472.102;47491 B17472.130;47585 B17472.133;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1741759) 67108864, degreeTerms% "15338 1;15340 -1;37964 -1;39733 -1;39789 -1;41883 -1;40202 -1;42672 -1;42741 -1;43330 -1;44257 -1;45584 -1;45604 -1;46157 -1;46258 -1;46787 -1;46826 -1;47118 -1;44633 -1;46542 -1;46572 -1;47330 -1;46897 -1;47441 -1;47477 -1;47571 -1;46917 -1;47469 -1;47491 -1;47585 -1;47626 -1;47674 -1;47694 -1;47724 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15340 B17472.131;37964 B17472.123;39733 B17472.82;39789 B17472.124;41883 B17472.83;40202 B17472.111;42672 B17472.84;42741 B17472.112;43330 B17472.85;44257 B17472.125;45584 B17472.86;45604 B17472.126;46157 B17472.87;46258 B17472.113;46787 B17472.150;46826 B17472.160;47118 B17472.89;44633 B17472.127;46542 B17472.98;46572 B17472.128;47330 B17472.143;46897 B17472.119;47441 B17472.152;47477 B17472.162;47571 B17472.101;46917 B17472.129;47469 B17472.102;47491 B17472.130;47585 B17472.133;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-564571) 33554432, degreeTerms% "15338 1;15339 -1;37970 -1;39744 -1;39793 -1;41891 -1;44241 -1;45569 -1;45610 -1;46167 -1;40221 -1;42711 -1;42753 -1;43348 -1;46275 -1;46800 -1;46834 -1;47130 -1;44633 -1;46542 -1;46572 -1;47330 -1;46897 -1;47441 -1;47477 -1;47571 -1;46917 -1;47469 -1;47491 -1;47585 -1;47626 -1;47674 -1;47694 -1;47724 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15339 B17472.131;37970 B17472.140;39744 B17472.90;39793 B17472.136;41891 B17472.91;44241 B17472.115;45569 B17472.151;45610 B17472.161;46167 B17472.93;40221 B17472.139;42711 B17472.94;42753 B17472.137;43348 B17472.95;46275 B17472.117;46800 B17472.155;46834 B17472.118;47130 B17472.97;44633 B17472.127;46542 B17472.98;46572 B17472.128;47330 B17472.143;46897 B17472.119;47441 B17472.152;47477 B17472.162;47571 B17472.101;46917 B17472.129;47469 B17472.102;47491 B17472.130;47585 B17472.133;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-894929) 67108864, degreeTerms% "15345 1;15351 -1;27257 -1;30283 -1;34294 -1;36646 -1;34324 -1;36656 -1;42037 -1;42844 -1;39734 -1;41884 -1;42674 -1;43331 -1;45585 -1;46158 -1;46789 -1;47119 -1;39739 -1;41891 -1;45567 -1;46169 -1;42717 -1;43351 -1;46803 -1;47134 -1;46538 -1;47330 -1;47440 -1;47572 -1;47473 -1;47587 -1;47675 -1;47725 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15351 B17472.131;27257 B17472.74;30283 B17472.75;34294 B17472.76;36646 B17472.77;34324 B17472.78;36656 B17472.79;42037 B17472.158;42844 B17472.81;39734 B17472.82;41884 B17472.83;42674 B17472.84;43331 B17472.85;45585 B17472.86;46158 B17472.87;46789 B17472.150;47119 B17472.89;39739 B17472.90;41891 B17472.142;45567 B17472.151;46169 B17472.93;42717 B17472.94;43351 B17472.95;46803 B17472.155;47134 B17472.97;46538 B17472.98;47330 B17472.132;47440 B17472.152;47572 B17472.101;47473 B17472.102;47587 B17472.133;47675 B17472.104;47725 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-20807) 1048576, degreeTerms% "15345 1;15350 -1;27279 -1;30283 -1;34357 -1;36646 -1;34384 -1;36656 -1;42051 -1;42844 -1;39790 -1;41884 -1;42743 -1;43331 -1;45605 -1;46158 -1;46828 -1;47119 -1;39776 -1;41891 -1;45601 -1;46169 -1;42777 -1;43351 -1;46838 -1;47134 -1;46563 -1;47330 -1;47476 -1;47572 -1;47495 -1;47587 -1;47695 -1;47725 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15350 B17472.131;27279 B17472.134;30283 B17472.75;34357 B17472.108;36646 B17472.77;34384 B17472.135;36656 B17472.79;42051 B17472.159;42844 B17472.81;39790 B17472.124;41884 B17472.83;42743 B17472.112;43331 B17472.85;45605 B17472.126;46158 B17472.87;46828 B17472.160;47119 B17472.89;39776 B17472.136;41891 B17472.142;45601 B17472.161;46169 B17472.93;42777 B17472.137;43351 B17472.95;46838 B17472.118;47134 B17472.97;46563 B17472.148;47330 B17472.132;47476 B17472.162;47572 B17472.101;47495 B17472.130;47587 B17472.133;47695 B17472.122;47725 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-415185) 33554432, degreeTerms% "15345 1;15349 -1;31098 -1;34294 -1;34357 -1;36646 -1;39863 -1;42037 -1;42051 -1;42844 -1;40203 -1;42674 -1;42743 -1;43331 -1;46260 -1;46789 -1;46828 -1;47119 -1;44230 -1;45567 -1;45601 -1;46169 -1;46311 -1;46803 -1;46838 -1;47134 -1;46885 -1;47440 -1;47476 -1;47572 -1;47627 -1;47675 -1;47695 -1;47725 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15349 B17472.131;31098 B17472.107;34294 B17472.76;34357 B17472.108;36646 B17472.77;39863 B17472.109;42037 B17472.158;42051 B17472.159;42844 B17472.81;40203 B17472.111;42674 B17472.84;42743 B17472.112;43331 B17472.85;46260 B17472.113;46789 B17472.150;46828 B17472.160;47119 B17472.89;44230 B17472.115;45567 B17472.151;45601 B17472.161;46169 B17472.93;46311 B17472.117;46803 B17472.155;46838 B17472.118;47134 B17472.97;46885 B17472.119;47440 B17472.152;47476 B17472.162;47572 B17472.101;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1014653) 67108864, degreeTerms% "15345 1;15348 -1;31140 -1;34324 -1;34384 -1;36656 -1;39863 -1;42037 -1;42051 -1;42844 -1;44289 -1;45585 -1;45605 -1;46158 -1;46260 -1;46789 -1;46828 -1;47119 -1;40250 -1;42717 -1;42777 -1;43351 -1;46311 -1;46803 -1;46838 -1;47134 -1;46941 -1;47473 -1;47495 -1;47587 -1;47627 -1;47675 -1;47695 -1;47725 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15348 B17472.131;31140 B17472.138;34324 B17472.78;34384 B17472.135;36656 B17472.79;39863 B17472.109;42037 B17472.158;42051 B17472.159;42844 B17472.81;44289 B17472.125;45585 B17472.86;45605 B17472.126;46158 B17472.87;46260 B17472.113;46789 B17472.150;46828 B17472.160;47119 B17472.89;40250 B17472.139;42717 B17472.94;42777 B17472.137;43351 B17472.95;46311 B17472.117;46803 B17472.155;46838 B17472.118;47134 B17472.97;46941 B17472.129;47473 B17472.102;47495 B17472.130;47587 B17472.133;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-17891) 1048576, degreeTerms% "15345 1;15347 -1;37965 -1;39734 -1;39790 -1;41884 -1;40203 -1;42674 -1;42743 -1;43331 -1;44289 -1;45585 -1;45605 -1;46158 -1;46260 -1;46789 -1;46828 -1;47119 -1;44618 -1;46538 -1;46563 -1;47330 -1;46885 -1;47440 -1;47476 -1;47572 -1;46941 -1;47473 -1;47495 -1;47587 -1;47627 -1;47675 -1;47695 -1;47725 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15347 B17472.131;37965 B17472.123;39734 B17472.82;39790 B17472.124;41884 B17472.83;40203 B17472.111;42674 B17472.84;42743 B17472.112;43331 B17472.85;44289 B17472.125;45585 B17472.86;45605 B17472.126;46158 B17472.87;46260 B17472.113;46789 B17472.150;46828 B17472.160;47119 B17472.89;44618 B17472.147;46538 B17472.98;46563 B17472.148;47330 B17472.132;46885 B17472.119;47440 B17472.152;47476 B17472.162;47572 B17472.101;46941 B17472.129;47473 B17472.102;47495 B17472.130;47587 B17472.133;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-9759) 524288, degreeTerms% "15345 1;15346 -1;37941 -1;39739 -1;39776 -1;41891 -1;44230 -1;45567 -1;45601 -1;46169 -1;40250 -1;42717 -1;42777 -1;43351 -1;46311 -1;46803 -1;46838 -1;47134 -1;44618 -1;46538 -1;46563 -1;47330 -1;46885 -1;47440 -1;47476 -1;47572 -1;46941 -1;47473 -1;47495 -1;47587 -1;47627 -1;47675 -1;47695 -1;47725 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15346 B17472.131;37941 B17472.140;39739 B17472.90;39776 B17472.136;41891 B17472.142;44230 B17472.115;45567 B17472.151;45601 B17472.161;46169 B17472.93;40250 B17472.139;42717 B17472.94;42777 B17472.137;43351 B17472.95;46311 B17472.117;46803 B17472.155;46838 B17472.118;47134 B17472.97;44618 B17472.147;46538 B17472.98;46563 B17472.148;47330 B17472.132;46885 B17472.119;47440 B17472.152;47476 B17472.162;47572 B17472.101;46941 B17472.129;47473 B17472.102;47495 B17472.130;47587 B17472.133;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-130349) 4194304, degreeTerms% "15352 1;15358 -1;27258 -1;30284 -1;34299 -1;36647 -1;34319 -1;36655 -1;42039 -1;42846 -1;39728 -1;41885 -1;42678 -1;43332 -1;45586 -1;46159 -1;46793 -1;47121 -1;39745 -1;41892 -1;45575 -1;46168 -1;42713 -1;43350 -1;46802 -1;47132 -1;46535 -1;47332 -1;47446 -1;47575 -1;47470 -1;47586 -1;47676 -1;47726 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15358 B17472.131;27258 B17472.74;30284 B17472.75;34299 B17472.76;36647 B17472.77;34319 B17472.78;36655 B17472.79;42039 B17472.158;42846 B17472.81;39728 B17472.82;41885 B17472.83;42678 B17472.84;43332 B17472.85;45586 B17472.86;46159 B17472.87;46793 B17472.150;47121 B17472.89;39745 B17472.90;41892 B17472.91;45575 B17472.151;46168 B17472.93;42713 B17472.94;43350 B17472.95;46802 B17472.155;47132 B17472.97;46535 B17472.98;47332 B17472.132;47446 B17472.152;47575 B17472.101;47470 B17472.102;47586 B17472.133;47676 B17472.104;47726 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2538131) 67108864, degreeTerms% "15352 1;15357 -1;27280 -1;30284 -1;34362 -1;36647 -1;34372 -1;36655 -1;42052 -1;42846 -1;39775 -1;41885 -1;42747 -1;43332 -1;45606 -1;46159 -1;46829 -1;47121 -1;39794 -1;41892 -1;45612 -1;46168 -1;42766 -1;43350 -1;46836 -1;47132 -1;46562 -1;47332 -1;47479 -1;47575 -1;47492 -1;47586 -1;47696 -1;47726 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15357 B17472.131;27280 B17472.134;30284 B17472.75;34362 B17472.108;36647 B17472.77;34372 B17472.135;36655 B17472.79;42052 B17472.159;42846 B17472.81;39775 B17472.124;41885 B17472.83;42747 B17472.112;43332 B17472.85;45606 B17472.126;46159 B17472.87;46829 B17472.160;47121 B17472.89;39794 B17472.136;41892 B17472.91;45612 B17472.116;46168 B17472.93;42766 B17472.137;43350 B17472.95;46836 B17472.118;47132 B17472.97;46562 B17472.128;47332 B17472.132;47479 B17472.162;47575 B17472.101;47492 B17472.130;47586 B17472.133;47696 B17472.122;47726 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-535915) 16777216, degreeTerms% "15352 1;15356 -1;31107 -1;34299 -1;34362 -1;36647 -1;39867 -1;42039 -1;42052 -1;42846 -1;40207 -1;42678 -1;42747 -1;43332 -1;46268 -1;46793 -1;46829 -1;47121 -1;44251 -1;45575 -1;45612 -1;46168 -1;46292 -1;46802 -1;46836 -1;47132 -1;46901 -1;47446 -1;47479 -1;47575 -1;47628 -1;47676 -1;47696 -1;47726 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15356 B17472.131;31107 B17472.107;34299 B17472.76;34362 B17472.108;36647 B17472.77;39867 B17472.109;42039 B17472.158;42052 B17472.159;42846 B17472.81;40207 B17472.111;42678 B17472.84;42747 B17472.112;43332 B17472.85;46268 B17472.113;46793 B17472.150;46829 B17472.160;47121 B17472.89;44251 B17472.115;45575 B17472.151;45612 B17472.116;46168 B17472.93;46292 B17472.117;46802 B17472.155;46836 B17472.118;47132 B17472.97;46901 B17472.119;47446 B17472.152;47479 B17472.162;47575 B17472.101;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1178337) 67108864, degreeTerms% "15352 1;15355 -1;31119 -1;34319 -1;34372 -1;36655 -1;39867 -1;42039 -1;42052 -1;42846 -1;44236 -1;45586 -1;45606 -1;46159 -1;46268 -1;46793 -1;46829 -1;47121 -1;40229 -1;42713 -1;42766 -1;43350 -1;46292 -1;46802 -1;46836 -1;47132 -1;46894 -1;47470 -1;47492 -1;47586 -1;47628 -1;47676 -1;47696 -1;47726 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15355 B17472.131;31119 B17472.138;34319 B17472.78;34372 B17472.135;36655 B17472.79;39867 B17472.109;42039 B17472.158;42052 B17472.159;42846 B17472.81;44236 B17472.125;45586 B17472.86;45606 B17472.126;46159 B17472.87;46268 B17472.113;46793 B17472.150;46829 B17472.160;47121 B17472.89;40229 B17472.139;42713 B17472.94;42766 B17472.137;43350 B17472.95;46292 B17472.117;46802 B17472.155;46836 B17472.118;47132 B17472.97;46894 B17472.129;47470 B17472.102;47492 B17472.130;47586 B17472.133;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1926213) 67108864, degreeTerms% "15352 1;15354 -1;37940 -1;39728 -1;39775 -1;41885 -1;40207 -1;42678 -1;42747 -1;43332 -1;44236 -1;45586 -1;45606 -1;46159 -1;46268 -1;46793 -1;46829 -1;47121 -1;44617 -1;46535 -1;46562 -1;47332 -1;46901 -1;47446 -1;47479 -1;47575 -1;46894 -1;47470 -1;47492 -1;47586 -1;47628 -1;47676 -1;47696 -1;47726 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15354 B17472.131;37940 B17472.123;39728 B17472.82;39775 B17472.124;41885 B17472.83;40207 B17472.111;42678 B17472.84;42747 B17472.112;43332 B17472.85;44236 B17472.125;45586 B17472.86;45606 B17472.126;46159 B17472.87;46268 B17472.113;46793 B17472.150;46829 B17472.160;47121 B17472.89;44617 B17472.127;46535 B17472.98;46562 B17472.128;47332 B17472.132;46901 B17472.119;47446 B17472.152;47479 B17472.162;47575 B17472.101;46894 B17472.129;47470 B17472.102;47492 B17472.130;47586 B17472.133;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1232937) 67108864, degreeTerms% "15352 1;15353 -1;37971 -1;39745 -1;39794 -1;41892 -1;44251 -1;45575 -1;45612 -1;46168 -1;40229 -1;42713 -1;42766 -1;43350 -1;46292 -1;46802 -1;46836 -1;47132 -1;44617 -1;46535 -1;46562 -1;47332 -1;46901 -1;47446 -1;47479 -1;47575 -1;46894 -1;47470 -1;47492 -1;47586 -1;47628 -1;47676 -1;47696 -1;47726 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15353 B17472.131;37971 B17472.140;39745 B17472.90;39794 B17472.136;41892 B17472.91;44251 B17472.115;45575 B17472.151;45612 B17472.116;46168 B17472.93;40229 B17472.139;42713 B17472.94;42766 B17472.137;43350 B17472.95;46292 B17472.117;46802 B17472.155;46836 B17472.118;47132 B17472.97;44617 B17472.127;46535 B17472.98;46562 B17472.128;47332 B17472.132;46901 B17472.119;47446 B17472.152;47479 B17472.162;47575 B17472.101;46894 B17472.129;47470 B17472.102;47492 B17472.130;47586 B17472.133;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1973573) 67108864, degreeTerms% "15359 1;15365 -1;27259 -1;30285 -1;34325 -1;36657 -1;34336 -1;36664 -1;42041 -1;42854 -1;39696 -1;41873 -1;42694 -1;43333 -1;45576 -1;46171 -1;46805 -1;47136 -1;39746 -1;41893 -1;45589 -1;46182 -1;42730 -1;43353 -1;46818 -1;47144 -1;46508 -1;47324 -1;47448 -1;47576 -1;47462 -1;47588 -1;47677 -1;47727 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15365 B17472.131;27259 B17472.74;30285 B17472.75;34325 B17472.76;36657 B17472.77;34336 B17472.78;36664 B17472.79;42041 B17472.149;42854 B17472.81;39696 B17472.82;41873 B17472.141;42694 B17472.84;43333 B17472.85;45576 B17472.154;46171 B17472.87;46805 B17472.150;47136 B17472.89;39746 B17472.90;41893 B17472.142;45589 B17472.151;46182 B17472.93;42730 B17472.94;43353 B17472.95;46818 B17472.96;47144 B17472.97;46508 B17472.98;47324 B17472.99;47448 B17472.152;47576 B17472.101;47462 B17472.156;47588 B17472.103;47677 B17472.104;47727 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1473521) 67108864, degreeTerms% "15359 1;15364 -1;27281 -1;30285 -1;34385 -1;36657 -1;34388 -1;36664 -1;42053 -1;42854 -1;39765 -1;41873 -1;42770 -1;43333 -1;45613 -1;46171 -1;46840 -1;47136 -1;39795 -1;41893 -1;45619 -1;46182 -1;42779 -1;43353 -1;46847 -1;47144 -1;46549 -1;47324 -1;47480 -1;47576 -1;47496 -1;47588 -1;47697 -1;47727 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15364 B17472.131;27281 B17472.134;30285 B17472.75;34385 B17472.108;36657 B17472.77;34388 B17472.135;36664 B17472.79;42053 B17472.110;42854 B17472.81;39765 B17472.124;41873 B17472.141;42770 B17472.112;43333 B17472.85;45613 B17472.126;46171 B17472.87;46840 B17472.114;47136 B17472.89;39795 B17472.136;41893 B17472.142;45619 B17472.116;46182 B17472.93;42779 B17472.137;43353 B17472.95;46847 B17472.118;47144 B17472.97;46549 B17472.128;47324 B17472.99;47480 B17472.120;47576 B17472.101;47496 B17472.130;47588 B17472.103;47697 B17472.122;47727 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-859605) 33554432, degreeTerms% "15359 1;15363 -1;31141 -1;34325 -1;34385 -1;36657 -1;39888 -1;42041 -1;42053 -1;42854 -1;40238 -1;42694 -1;42770 -1;43333 -1;46314 -1;46805 -1;46840 -1;47136 -1;44290 -1;45589 -1;45619 -1;46182 -1;46321 -1;46818 -1;46847 -1;47144 -1;46926 -1;47448 -1;47480 -1;47576 -1;47629 -1;47677 -1;47697 -1;47727 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15363 B17472.131;31141 B17472.107;34325 B17472.76;34385 B17472.108;36657 B17472.77;39888 B17472.109;42041 B17472.149;42053 B17472.110;42854 B17472.81;40238 B17472.111;42694 B17472.84;42770 B17472.112;43333 B17472.85;46314 B17472.113;46805 B17472.150;46840 B17472.114;47136 B17472.89;44290 B17472.115;45589 B17472.151;45619 B17472.116;46182 B17472.93;46321 B17472.117;46818 B17472.96;46847 B17472.118;47144 B17472.97;46926 B17472.119;47448 B17472.152;47480 B17472.120;47576 B17472.101;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-626529) 33554432, degreeTerms% "15359 1;15362 -1;31146 -1;34336 -1;34388 -1;36664 -1;39888 -1;42041 -1;42053 -1;42854 -1;44267 -1;45576 -1;45613 -1;46171 -1;46314 -1;46805 -1;46840 -1;47136 -1;40263 -1;42730 -1;42779 -1;43353 -1;46321 -1;46818 -1;46847 -1;47144 -1;46947 -1;47462 -1;47496 -1;47588 -1;47629 -1;47677 -1;47697 -1;47727 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15362 B17472.131;31146 B17472.138;34336 B17472.78;34388 B17472.135;36664 B17472.79;39888 B17472.109;42041 B17472.149;42053 B17472.110;42854 B17472.81;44267 B17472.125;45576 B17472.154;45613 B17472.126;46171 B17472.87;46314 B17472.113;46805 B17472.150;46840 B17472.114;47136 B17472.89;40263 B17472.139;42730 B17472.94;42779 B17472.137;43353 B17472.95;46321 B17472.117;46818 B17472.96;46847 B17472.118;47144 B17472.97;46947 B17472.129;47462 B17472.156;47496 B17472.130;47588 B17472.103;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1245365) 67108864, degreeTerms% "15359 1;15361 -1;37924 -1;39696 -1;39765 -1;41873 -1;40238 -1;42694 -1;42770 -1;43333 -1;44267 -1;45576 -1;45613 -1;46171 -1;46314 -1;46805 -1;46840 -1;47136 -1;44598 -1;46508 -1;46549 -1;47324 -1;46926 -1;47448 -1;47480 -1;47576 -1;46947 -1;47462 -1;47496 -1;47588 -1;47629 -1;47677 -1;47697 -1;47727 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15361 B17472.131;37924 B17472.123;39696 B17472.82;39765 B17472.124;41873 B17472.141;40238 B17472.111;42694 B17472.84;42770 B17472.112;43333 B17472.85;44267 B17472.125;45576 B17472.154;45613 B17472.126;46171 B17472.87;46314 B17472.113;46805 B17472.150;46840 B17472.114;47136 B17472.89;44598 B17472.127;46508 B17472.98;46549 B17472.128;47324 B17472.99;46926 B17472.119;47448 B17472.152;47480 B17472.120;47576 B17472.101;46947 B17472.129;47462 B17472.156;47496 B17472.130;47588 B17472.103;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-692389) 33554432, degreeTerms% "15359 1;15360 -1;37972 -1;39746 -1;39795 -1;41893 -1;44290 -1;45589 -1;45619 -1;46182 -1;40263 -1;42730 -1;42779 -1;43353 -1;46321 -1;46818 -1;46847 -1;47144 -1;44598 -1;46508 -1;46549 -1;47324 -1;46926 -1;47448 -1;47480 -1;47576 -1;46947 -1;47462 -1;47496 -1;47588 -1;47629 -1;47677 -1;47697 -1;47727 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15360 B17472.131;37972 B17472.140;39746 B17472.90;39795 B17472.136;41893 B17472.142;44290 B17472.115;45589 B17472.151;45619 B17472.116;46182 B17472.93;40263 B17472.139;42730 B17472.94;42779 B17472.137;43353 B17472.95;46321 B17472.117;46818 B17472.96;46847 B17472.118;47144 B17472.97;44598 B17472.127;46508 B17472.98;46549 B17472.128;47324 B17472.99;46926 B17472.119;47448 B17472.152;47480 B17472.120;47576 B17472.101;46947 B17472.129;47462 B17472.156;47496 B17472.130;47588 B17472.103;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1003427) 67108864, degreeTerms% "15366 1;15370 -1;27260 -1;30286 -1;34326 -2;36658 -2;42042 -1;42855 -1;39700 -2;41876 -2;42697 -2;43335 -2;45578 -2;46173 -2;46807 -2;47137 -2;46509 -1;47325 -1;47450 -2;47578 -2;47678 -1;47728 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15370 B17472.106;27260 B17472.74;30286 B17472.75;34326 B17472.76;36658 B17472.77;34326 B17472.78;36658 B17472.79;42042 B17472.153;42855 B17472.81;39700 B17472.82;41876 B17472.141;42697 B17472.84;43335 B17472.85;45578 B17472.154;46173 B17472.87;46807 B17472.150;47137 B17472.89;39700 B17472.90;41876 B17472.142;45578 B17472.151;46173 B17472.93;42697 B17472.94;43335 B17472.95;46807 B17472.155;47137 B17472.97;46509 B17472.98;47325 B17472.99;47450 B17472.152;47578 B17472.101;47450 B17472.156;47578 B17472.103;47678 B17472.104;47728 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-118519) 16777216, degreeTerms% "15366 1;15369 -1;27282 -1;30286 -1;34386 -2;36658 -2;42054 -1;42855 -1;39770 -2;41876 -2;42772 -2;43335 -2;45614 -2;46173 -2;46841 -2;47137 -2;46552 -1;47325 -1;47482 -2;47578 -2;47698 -1;47728 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15369 B17472.106;27282 B17472.134;30286 B17472.75;34386 B17472.108;36658 B17472.77;34386 B17472.135;36658 B17472.79;42054 B17472.110;42855 B17472.81;39770 B17472.124;41876 B17472.141;42772 B17472.112;43335 B17472.85;45614 B17472.126;46173 B17472.87;46841 B17472.114;47137 B17472.89;39770 B17472.136;41876 B17472.142;45614 B17472.116;46173 B17472.93;42772 B17472.137;43335 B17472.95;46841 B17472.118;47137 B17472.97;46552 B17472.128;47325 B17472.99;47482 B17472.120;47578 B17472.101;47482 B17472.130;47578 B17472.103;47698 B17472.122;47728 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-863977) 67108864, degreeTerms% "15366 1;15368 -1;31142 -1;34326 -1;34386 -1;36658 -1;39889 -1;42042 -1;42054 -1;42855 -1;40244 -1;42697 -1;42772 -1;43335 -1;46315 -2;46807 -2;46841 -2;47137 -2;44272 -1;45578 -1;45614 -1;46173 -1;46930 -1;47450 -1;47482 -1;47578 -1;47630 -1;47678 -1;47698 -1;47728 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15368 B17472.106;31142 B17472.107;34326 B17472.76;34386 B17472.108;36658 B17472.77;39889 B17472.109;42042 B17472.153;42054 B17472.110;42855 B17472.81;40244 B17472.111;42697 B17472.84;42772 B17472.112;43335 B17472.85;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.89;44272 B17472.115;45578 B17472.151;45614 B17472.116;46173 B17472.93;46315 B17472.117;46807 B17472.155;46841 B17472.118;47137 B17472.97;46930 B17472.119;47450 B17472.152;47482 B17472.120;47578 B17472.101;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-863977) 67108864, degreeTerms% "15366 1;15368 -1;31142 -1;34326 -1;34386 -1;36658 -1;39889 -1;42042 -1;42054 -1;42855 -1;44272 -1;45578 -1;45614 -1;46173 -1;46315 -2;46807 -2;46841 -2;47137 -2;40244 -1;42697 -1;42772 -1;43335 -1;46930 -1;47450 -1;47482 -1;47578 -1;47630 -1;47678 -1;47698 -1;47728 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15368 B17472.106;31142 B17472.107;34326 B17472.76;34386 B17472.108;36658 B17472.77;39889 B17472.109;42042 B17472.153;42054 B17472.110;42855 B17472.81;40244 B17472.111;42697 B17472.84;42772 B17472.112;43335 B17472.85;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.89;44272 B17472.115;45578 B17472.151;45614 B17472.116;46173 B17472.93;46315 B17472.117;46807 B17472.155;46841 B17472.118;47137 B17472.97;46930 B17472.119;47450 B17472.152;47482 B17472.120;47578 B17472.101;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-832381) 67108864, degreeTerms% "15366 1;15367 -1;37931 -1;39700 -1;39770 -1;41876 -1;40244 -1;42697 -1;42772 -1;43335 -1;44272 -1;45578 -1;45614 -1;46173 -1;46315 -1;46807 -1;46841 -1;47137 -1;44602 -1;46509 -1;46552 -1;47325 -1;46930 -2;47450 -2;47482 -2;47578 -2;47630 -1;47678 -1;47698 -1;47728 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15367 B17472.106;37931 B17472.123;39700 B17472.82;39770 B17472.124;41876 B17472.141;40244 B17472.111;42697 B17472.84;42772 B17472.112;43335 B17472.85;44272 B17472.125;45578 B17472.154;45614 B17472.126;46173 B17472.87;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.89;44602 B17472.127;46509 B17472.98;46552 B17472.128;47325 B17472.99;46930 B17472.119;47450 B17472.152;47482 B17472.120;47578 B17472.101;46930 B17472.129;47450 B17472.156;47482 B17472.130;47578 B17472.103;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-832381) 67108864, degreeTerms% "15366 1;15367 -1;37931 -1;39700 -1;39770 -1;41876 -1;44272 -1;45578 -1;45614 -1;46173 -1;40244 -1;42697 -1;42772 -1;43335 -1;46315 -1;46807 -1;46841 -1;47137 -1;44602 -1;46509 -1;46552 -1;47325 -1;46930 -2;47450 -2;47482 -2;47578 -2;47630 -1;47678 -1;47698 -1;47728 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15367 B17472.106;37931 B17472.123;39700 B17472.82;39770 B17472.124;41876 B17472.141;40244 B17472.111;42697 B17472.84;42772 B17472.112;43335 B17472.85;44272 B17472.125;45578 B17472.154;45614 B17472.126;46173 B17472.87;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.89;44602 B17472.127;46509 B17472.98;46552 B17472.128;47325 B17472.99;46930 B17472.119;47450 B17472.152;47482 B17472.120;47578 B17472.101;46930 B17472.129;47450 B17472.156;47482 B17472.130;47578 B17472.103;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-889439) 67108864, degreeTerms% "15371 1;15376 -1;27264 -1;30288 -1;34333 -1;36659 -1;34344 -1;36666 -1;42046 -1;42856 -1;39702 -1;41878 -1;42702 -1;43336 -1;45584 -1;46174 -1;46813 -1;47138 -1;39753 -1;41895 -1;45598 -1;46183 -1;42737 -1;43354 -1;46822 -1;47145 -1;46514 -1;47327 -1;47456 -1;47579 -1;47469 -1;47589 -1;47681 -1;47729 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15376 B17472.144;27264 B17472.74;30288 B17472.75;34333 B17472.76;36659 B17472.77;34344 B17472.78;36666 B17472.79;42046 B17472.149;42856 B17472.81;39702 B17472.82;41878 B17472.141;42702 B17472.84;43336 B17472.85;45584 B17472.154;46174 B17472.87;46813 B17472.150;47138 B17472.89;39753 B17472.90;41895 B17472.142;45598 B17472.151;46183 B17472.93;42737 B17472.94;43354 B17472.95;46822 B17472.96;47145 B17472.97;46514 B17472.98;47327 B17472.99;47456 B17472.152;47579 B17472.101;47469 B17472.156;47589 B17472.103;47681 B17472.104;47729 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-889439) 67108864, degreeTerms% "15371 1;15376 -1;27264 -1;30288 -1;34333 -1;36659 -1;34344 -1;36666 -1;42046 -1;42856 -1;39702 -1;41878 -1;42702 -1;43336 -1;45584 -1;46174 -1;46813 -1;47138 -1;39753 -1;41895 -1;45598 -1;46183 -1;42737 -1;43354 -1;46822 -1;47145 -1;46514 -1;47327 -1;47456 -1;47579 -1;47469 -1;47589 -1;47681 -1;47729 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-372427) 33554432, degreeTerms% "15371 1;15375 -1;31143 -1;34333 -2;36659 -1;39890 -1;42046 -2;42856 -1;40239 -1;42702 -2;43336 -1;46316 -1;46813 -2;47138 -1;44291 -1;45598 -2;46183 -1;46322 -1;46822 -2;47145 -1;46927 -1;47456 -2;47579 -1;47631 -1;47681 -2;47729 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15375 B17472.131;31143 B17472.107;34333 B17472.76;34333 B17472.108;36659 B17472.77;39890 B17472.109;42046 B17472.149;42046 B17472.159;42856 B17472.81;40239 B17472.111;42702 B17472.84;42702 B17472.112;43336 B17472.85;46316 B17472.113;46813 B17472.150;46813 B17472.160;47138 B17472.89;44291 B17472.115;45598 B17472.151;45598 B17472.161;46183 B17472.93;46322 B17472.117;46822 B17472.96;46822 B17472.118;47145 B17472.97;46927 B17472.119;47456 B17472.152;47456 B17472.162;47579 B17472.101;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1213513) 67108864, degreeTerms% "15371 1;15374 -1;31147 -1;34344 -2;36666 -1;39890 -1;42046 -2;42856 -1;44268 -1;45584 -2;46174 -1;46316 -1;46813 -2;47138 -1;40264 -1;42737 -2;43354 -1;46322 -1;46822 -2;47145 -1;46948 -1;47469 -2;47589 -1;47631 -1;47681 -2;47729 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15374 B17472.131;31147 B17472.138;34344 B17472.78;34344 B17472.135;36666 B17472.79;39890 B17472.109;42046 B17472.149;42046 B17472.159;42856 B17472.81;44268 B17472.125;45584 B17472.154;45584 B17472.174;46174 B17472.87;46316 B17472.113;46813 B17472.150;46813 B17472.160;47138 B17472.89;40264 B17472.139;42737 B17472.94;42737 B17472.137;43354 B17472.95;46322 B17472.117;46822 B17472.96;46822 B17472.118;47145 B17472.97;46948 B17472.129;47469 B17472.156;47469 B17472.176;47589 B17472.103;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17584
end
