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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17856
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayCompact.Counts7Part130
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870
public import ENReplay.Keys.P066

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1697623) 67108864, degreeTerms% "15738 1;15740 -1;38004 -1;40290 -1;40335 -2;42847 -2;42866 -1;43505 -1;44578 -1;46332 -1;46356 -2;47122 -2;47150 -1;47235 -1;44715 -1;46997 -1;47046 -2;47588 -2;47603 -1;47727 -1;47169 -1;47738 -1;47765 -2;47819 -2;47834 -1;47853 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15740 B17856.131;38004 B17856.168;40290 B17856.107;40335 B17856.163;42847 B17856.108;40335 B17856.136;42847 B17856.109;42866 B17856.137;43505 B17856.110;44578 B17856.151;46332 B17856.182;46356 B17856.152;47122 B17856.112;46356 B17856.138;47122 B17856.113;47150 B17856.139;47235 B17856.114;44715 B17856.159;46997 B17856.123;47046 B17856.160;47588 B17856.124;47046 B17856.144;47588 B17856.125;47603 B17856.145;47727 B17856.167;47169 B17856.155;47738 B17856.184;47765 B17856.156;47819 B17856.128;47765 B17856.146;47819 B17856.129;47834 B17856.147;47853 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4090959) 67108864, degreeTerms% "15738 1;15739 -1;43697 -1;44538 -1;44567 -2;46171 -2;46195 -1;47299 -1;44679 -1;46960 -1;47014 -2;47560 -2;47594 -1;47716 -1;44715 -1;46997 -1;47046 -2;47588 -2;47603 -1;47727 -1;47169 -1;47738 -1;47765 -2;47819 -2;47834 -1;47853 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15739 B17856.131;43697 B17856.157;44538 B17856.115;44567 B17856.158;46171 B17856.116;44567 B17856.140;46171 B17856.117;46195 B17856.141;47299 B17856.165;44679 B17856.153;46960 B17856.119;47014 B17856.154;47560 B17856.166;47014 B17856.142;47560 B17856.183;47594 B17856.143;47716 B17856.122;44715 B17856.159;46997 B17856.123;47046 B17856.160;47588 B17856.124;47046 B17856.144;47588 B17856.125;47603 B17856.145;47727 B17856.167;47169 B17856.155;47738 B17856.184;47765 B17856.156;47819 B17856.128;47765 B17856.146;47819 B17856.129;47834 B17856.147;47853 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2922991) 67108864, degreeTerms% "15744 1;15748 -1;31258 -1;34655 -2;36767 -1;40267 -2;42834 -4;43499 -2;46333 -1;47123 -2;47236 -1;44539 -1;46172 -2;47301 -1;46963 -2;47564 -4;47719 -2;47739 -1;47820 -2;47854 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15748 B17856.131;31258 B17856.99;34655 B17856.100;34655 B17856.101;36767 B17856.102;40267 B17856.103;42834 B17856.164;42834 B17856.181;43499 B17856.106;40267 B17856.107;42834 B17856.169;42834 B17856.185;43499 B17856.110;46333 B17856.182;47123 B17856.112;47123 B17856.113;47236 B17856.114;44539 B17856.115;46172 B17856.116;46172 B17856.117;47301 B17856.165;46963 B17856.119;47564 B17856.166;47564 B17856.183;47719 B17856.122;46963 B17856.123;47564 B17856.170;47564 B17856.186;47719 B17856.126;47739 B17856.184;47820 B17856.128;47820 B17856.129;47854 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2914335) 67108864, degreeTerms% "15744 1;15747 -1;31282 -1;34655 -1;34679 -1;36767 -1;40319 -2;42834 -2;42864 -2;43499 -2;46357 -1;47123 -1;47151 -1;47236 -1;44568 -1;46172 -1;46196 -1;47301 -1;47022 -2;47564 -2;47596 -2;47719 -2;47766 -1;47820 -1;47835 -1;47854 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15747 B17856.161;31282 B17856.162;34655 B17856.100;34679 B17856.133;36767 B17856.102;40319 B17856.150;42834 B17856.164;42864 B17856.135;43499 B17856.106;40319 B17856.163;42834 B17856.169;42864 B17856.137;43499 B17856.110;46357 B17856.152;47123 B17856.112;47151 B17856.139;47236 B17856.114;44568 B17856.158;46172 B17856.116;46196 B17856.141;47301 B17856.165;47022 B17856.154;47564 B17856.166;47596 B17856.143;47719 B17856.122;47022 B17856.160;47564 B17856.170;47596 B17856.145;47719 B17856.126;47766 B17856.156;47820 B17856.128;47835 B17856.147;47854 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2914335) 67108864, degreeTerms% "15744 1;15747 -1;31282 -1;34655 -1;34679 -1;36767 -1;40319 -2;42834 -2;42864 -2;43499 -2;46357 -1;47123 -1;47151 -1;47236 -1;44568 -1;46172 -1;46196 -1;47301 -1;47022 -2;47564 -2;47596 -2;47719 -2;47766 -1;47820 -1;47835 -1;47854 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-985389) 67108864, degreeTerms% "15744 1;15746 -1;37984 -1;40267 -1;40319 -2;42834 -2;42864 -1;43499 -1;44581 -1;46333 -1;46357 -2;47123 -2;47151 -1;47236 -1;44687 -1;46963 -1;47022 -2;47564 -2;47596 -1;47719 -1;47172 -1;47739 -1;47766 -2;47820 -2;47835 -1;47854 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15746 B17856.148;37984 B17856.149;40267 B17856.103;40319 B17856.150;42834 B17856.164;40319 B17856.134;42834 B17856.181;42864 B17856.135;43499 B17856.106;44581 B17856.151;46333 B17856.182;46357 B17856.152;47123 B17856.112;46357 B17856.138;47123 B17856.113;47151 B17856.139;47236 B17856.114;44687 B17856.153;46963 B17856.119;47022 B17856.154;47564 B17856.166;47022 B17856.142;47564 B17856.183;47596 B17856.143;47719 B17856.122;47172 B17856.155;47739 B17856.184;47766 B17856.156;47820 B17856.128;47766 B17856.146;47820 B17856.129;47835 B17856.147;47854 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-985389) 67108864, degreeTerms% "15744 1;15746 -1;37984 -1;40267 -1;40319 -2;42834 -2;42864 -1;43499 -1;44581 -1;46333 -1;46357 -2;47123 -2;47151 -1;47236 -1;44687 -1;46963 -1;47022 -2;47564 -2;47596 -1;47719 -1;47172 -1;47739 -1;47766 -2;47820 -2;47835 -1;47854 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2647341) 67108864, degreeTerms% "15744 1;15745 -1;43698 -1;44539 -1;44568 -2;46172 -2;46196 -1;47301 -1;44687 -2;46963 -2;47022 -4;47564 -4;47596 -2;47719 -2;47172 -1;47739 -1;47766 -2;47820 -2;47835 -1;47854 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15745 B17856.131;43698 B17856.157;44539 B17856.115;44568 B17856.158;46172 B17856.116;44568 B17856.140;46172 B17856.117;46196 B17856.141;47301 B17856.165;44687 B17856.153;46963 B17856.119;47022 B17856.154;47564 B17856.166;47022 B17856.142;47564 B17856.183;47596 B17856.143;47719 B17856.122;44687 B17856.159;46963 B17856.123;47022 B17856.160;47564 B17856.170;47022 B17856.144;47564 B17856.186;47596 B17856.145;47719 B17856.126;47172 B17856.155;47739 B17856.184;47766 B17856.156;47820 B17856.128;47766 B17856.146;47820 B17856.129;47835 B17856.147;47854 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1055505) 33554432, degreeTerms% "15749 1;15754 -1;31259 -1;34656 -2;36768 -1;40268 -1;42835 -2;43500 -1;40291 -1;42848 -2;43507 -1;46335 -1;47125 -2;47237 -1;44520 -1;46151 -2;47300 -1;46961 -1;47562 -2;47718 -1;46974 -1;47578 -2;47728 -1;47740 -1;47821 -2;47855 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15754 B17856.131;31259 B17856.99;34656 B17856.100;34656 B17856.101;36768 B17856.102;40268 B17856.103;42835 B17856.164;42835 B17856.181;43500 B17856.106;40291 B17856.107;42848 B17856.169;42848 B17856.185;43507 B17856.110;46335 B17856.182;47125 B17856.112;47125 B17856.113;47237 B17856.114;44520 B17856.115;46151 B17856.116;46151 B17856.117;47300 B17856.118;46961 B17856.119;47562 B17856.166;47562 B17856.183;47718 B17856.122;46974 B17856.123;47578 B17856.170;47578 B17856.186;47728 B17856.126;47740 B17856.184;47821 B17856.128;47821 B17856.129;47855 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-798855) 33554432, degreeTerms% "15749 1;15753 -1;31283 -1;34656 -1;34680 -1;36768 -1;40320 -1;42835 -1;42865 -1;43500 -1;40336 -1;42848 -1;42867 -1;43507 -1;46358 -1;47125 -1;47152 -1;47237 -1;44557 -1;46151 -1;46190 -1;47300 -1;47018 -1;47562 -1;47595 -1;47718 -1;47039 -1;47578 -1;47599 -1;47728 -1;47767 -1;47821 -1;47836 -1;47855 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15753 B17856.161;31283 B17856.162;34656 B17856.100;34680 B17856.133;36768 B17856.102;40320 B17856.150;42835 B17856.164;42865 B17856.135;43500 B17856.106;40336 B17856.163;42848 B17856.169;42867 B17856.137;43507 B17856.110;46358 B17856.152;47125 B17856.112;47152 B17856.139;47237 B17856.114;44557 B17856.158;46151 B17856.116;46190 B17856.141;47300 B17856.118;47018 B17856.154;47562 B17856.166;47595 B17856.143;47718 B17856.122;47039 B17856.160;47578 B17856.170;47599 B17856.145;47728 B17856.126;47767 B17856.156;47821 B17856.128;47836 B17856.147;47855 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-798855) 33554432, degreeTerms% "15749 1;15753 -1;31283 -1;34656 -1;34680 -1;36768 -1;40320 -1;42835 -1;42865 -1;43500 -1;40336 -1;42848 -1;42867 -1;43507 -1;46358 -1;47125 -1;47152 -1;47237 -1;44557 -1;46151 -1;46190 -1;47300 -1;47018 -1;47562 -1;47595 -1;47718 -1;47039 -1;47578 -1;47599 -1;47728 -1;47767 -1;47821 -1;47836 -1;47855 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1805041) 67108864, degreeTerms% "15749 1;15752 -1;37985 -1;40268 -1;40320 -2;42835 -2;42865 -1;43500 -1;44585 -1;46335 -1;46358 -2;47125 -2;47152 -1;47237 -1;44683 -1;46961 -1;47018 -2;47562 -2;47595 -1;47718 -1;47175 -1;47740 -1;47767 -2;47821 -2;47836 -1;47855 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15752 B17856.131;37985 B17856.149;40268 B17856.103;40320 B17856.150;42835 B17856.164;40320 B17856.134;42835 B17856.181;42865 B17856.135;43500 B17856.106;44585 B17856.151;46335 B17856.182;46358 B17856.152;47125 B17856.112;46358 B17856.138;47125 B17856.113;47152 B17856.139;47237 B17856.114;44683 B17856.153;46961 B17856.119;47018 B17856.154;47562 B17856.166;47018 B17856.142;47562 B17856.183;47595 B17856.143;47718 B17856.122;47175 B17856.155;47740 B17856.184;47767 B17856.156;47821 B17856.128;47767 B17856.146;47821 B17856.129;47836 B17856.147;47855 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-297079) 16777216, degreeTerms% "15749 1;15751 -1;38005 -1;40291 -1;40336 -2;42848 -2;42867 -1;43507 -1;44585 -1;46335 -1;46358 -2;47125 -2;47152 -1;47237 -1;44705 -1;46974 -1;47039 -2;47578 -2;47599 -1;47728 -1;47175 -1;47740 -1;47767 -2;47821 -2;47836 -1;47855 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15751 B17856.131;38005 B17856.168;40291 B17856.107;40336 B17856.163;42848 B17856.169;40336 B17856.136;42848 B17856.185;42867 B17856.137;43507 B17856.110;44585 B17856.151;46335 B17856.182;46358 B17856.152;47125 B17856.112;46358 B17856.138;47125 B17856.113;47152 B17856.139;47237 B17856.114;44705 B17856.159;46974 B17856.123;47039 B17856.160;47578 B17856.170;47039 B17856.144;47578 B17856.186;47599 B17856.145;47728 B17856.126;47175 B17856.155;47740 B17856.184;47767 B17856.156;47821 B17856.128;47767 B17856.146;47821 B17856.129;47836 B17856.147;47855 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-325149) 16777216, degreeTerms% "15749 1;15750 -1;43684 -1;44520 -1;44557 -2;46151 -2;46190 -1;47300 -1;44683 -1;46961 -1;47018 -2;47562 -2;47595 -1;47718 -1;44705 -1;46974 -1;47039 -2;47578 -2;47599 -1;47728 -1;47175 -1;47740 -1;47767 -2;47821 -2;47836 -1;47855 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15750 B17856.131;43684 B17856.157;44520 B17856.115;44557 B17856.158;46151 B17856.116;44557 B17856.140;46151 B17856.117;46190 B17856.141;47300 B17856.118;44683 B17856.153;46961 B17856.119;47018 B17856.154;47562 B17856.166;47018 B17856.142;47562 B17856.183;47595 B17856.143;47718 B17856.122;44705 B17856.159;46974 B17856.123;47039 B17856.160;47578 B17856.170;47039 B17856.144;47578 B17856.186;47599 B17856.145;47728 B17856.126;47175 B17856.155;47740 B17856.184;47767 B17856.156;47821 B17856.128;47767 B17856.146;47821 B17856.129;47836 B17856.147;47855 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2926809) 67108864, degreeTerms% "15755 1;15760 -1;31262 -1;34658 -1;34662 -1;36769 -1;40270 -1;42837 -1;42842 -1;43501 -1;40297 -1;42849 -1;42852 -1;43508 -1;46338 -1;47126 -1;47130 -1;47238 -1;44544 -1;46174 -1;46179 -1;47302 -1;46965 -1;47565 -1;47570 -1;47720 -1;47005 -1;47589 -1;47592 -1;47729 -1;47744 -1;47822 -1;47825 -1;47856 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15760 B17856.98;31262 B17856.99;34658 B17856.100;34662 B17856.101;36769 B17856.102;40270 B17856.103;42837 B17856.164;42842 B17856.181;43501 B17856.106;40297 B17856.107;42849 B17856.108;42852 B17856.109;43508 B17856.110;46338 B17856.182;47126 B17856.112;47130 B17856.113;47238 B17856.114;44544 B17856.115;46174 B17856.116;46179 B17856.117;47302 B17856.165;46965 B17856.119;47565 B17856.166;47570 B17856.183;47720 B17856.122;47005 B17856.123;47589 B17856.124;47592 B17856.125;47729 B17856.167;47744 B17856.184;47822 B17856.128;47825 B17856.129;47856 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2926809) 67108864, degreeTerms% "15755 1;15760 -1;31262 -1;34658 -1;34662 -1;36769 -1;40270 -1;42837 -1;42842 -1;43501 -1;40297 -1;42849 -1;42852 -1;43508 -1;46338 -1;47126 -1;47130 -1;47238 -1;44544 -1;46174 -1;46179 -1;47302 -1;46965 -1;47565 -1;47570 -1;47720 -1;47005 -1;47589 -1;47592 -1;47729 -1;47744 -1;47822 -1;47825 -1;47856 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows17984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2566473) 67108864, degreeTerms% "15755 1;15759 -1;31284 -1;34662 -2;36769 -1;40315 -1;42842 -2;43501 -1;40337 -1;42852 -2;43508 -1;46357 -1;47130 -2;47238 -1;44569 -1;46179 -2;47302 -1;47015 -1;47570 -2;47720 -1;47047 -1;47592 -2;47729 -1;47766 -1;47825 -2;47856 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15759 B17856.131;31284 B17856.132;34662 B17856.101;34662 B17856.133;36769 B17856.102;40315 B17856.134;42842 B17856.181;42842 B17856.187;43501 B17856.106;40337 B17856.136;42852 B17856.109;42852 B17856.137;43508 B17856.110;46357 B17856.171;47130 B17856.113;47130 B17856.139;47238 B17856.114;44569 B17856.140;46179 B17856.117;46179 B17856.141;47302 B17856.165;47015 B17856.142;47570 B17856.183;47570 B17856.188;47720 B17856.122;47047 B17856.144;47592 B17856.125;47592 B17856.145;47729 B17856.167;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3012281) 67108864, degreeTerms% "15755 1;15758 -1;37980 -1;40270 -2;42837 -1;40315 -1;42842 -2;43501 -1;44579 -1;46338 -2;47126 -1;46357 -1;47130 -2;47238 -1;44680 -1;46965 -2;47565 -1;47015 -1;47570 -2;47720 -1;47170 -1;47744 -2;47822 -1;47766 -1;47825 -2;47856 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15758 B17856.131;37980 B17856.149;40270 B17856.103;40270 B17856.150;42837 B17856.164;40315 B17856.134;42842 B17856.181;42842 B17856.187;43501 B17856.106;44579 B17856.151;46338 B17856.182;46338 B17856.189;47126 B17856.112;46357 B17856.171;47130 B17856.113;47130 B17856.139;47238 B17856.114;44680 B17856.153;46965 B17856.119;46965 B17856.154;47565 B17856.166;47015 B17856.142;47570 B17856.183;47570 B17856.188;47720 B17856.122;47170 B17856.155;47744 B17856.184;47744 B17856.190;47822 B17856.128;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2231491) 33554432, degreeTerms% "15755 1;15757 -1;38006 -1;40297 -2;42849 -1;40337 -1;42852 -2;43508 -1;44579 -1;46338 -2;47126 -1;46357 -1;47130 -2;47238 -1;44716 -1;47005 -2;47589 -1;47047 -1;47592 -2;47729 -1;47170 -1;47744 -2;47822 -1;47766 -1;47825 -2;47856 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15757 B17856.131;38006 B17856.168;40297 B17856.107;40297 B17856.163;42849 B17856.108;40337 B17856.136;42852 B17856.109;42852 B17856.137;43508 B17856.110;44579 B17856.151;46338 B17856.182;46338 B17856.189;47126 B17856.112;46357 B17856.171;47130 B17856.113;47130 B17856.139;47238 B17856.114;44716 B17856.159;47005 B17856.123;47005 B17856.160;47589 B17856.124;47047 B17856.144;47592 B17856.125;47592 B17856.145;47729 B17856.167;47170 B17856.155;47744 B17856.184;47744 B17856.190;47822 B17856.128;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-239553) 4194304, degreeTerms% "15755 1;15756 -1;43699 -1;44544 -2;46174 -1;44569 -1;46179 -2;47302 -1;44680 -1;46965 -2;47565 -1;47015 -1;47570 -2;47720 -1;44716 -1;47005 -2;47589 -1;47047 -1;47592 -2;47729 -1;47170 -1;47744 -2;47822 -1;47766 -1;47825 -2;47856 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15756 B17856.131;43699 B17856.157;44544 B17856.115;44544 B17856.158;46174 B17856.116;44569 B17856.140;46179 B17856.117;46179 B17856.141;47302 B17856.165;44680 B17856.153;46965 B17856.119;46965 B17856.154;47565 B17856.166;47015 B17856.142;47570 B17856.183;47570 B17856.188;47720 B17856.122;44716 B17856.159;47005 B17856.123;47005 B17856.160;47589 B17856.124;47047 B17856.144;47592 B17856.125;47592 B17856.145;47729 B17856.167;47170 B17856.155;47744 B17856.184;47744 B17856.190;47822 B17856.128;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-705863) 67108864, degreeTerms% "15761 1;15765 -1;31263 -1;34659 -1;34663 -1;36770 -1;40274 -1;42839 -2;42845 -1;43502 -2;40293 -1;42851 -1;46340 -1;47127 -1;47131 -1;47239 -1;44545 -1;46175 -1;46180 -1;47304 -1;46971 -1;47569 -2;47574 -1;47723 -2;46999 -1;47590 -1;47746 -1;47823 -1;47826 -1;47857 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15765 B17856.191;31263 B17856.99;34659 B17856.100;34663 B17856.101;36770 B17856.102;40274 B17856.103;42839 B17856.164;42845 B17856.181;43502 B17856.106;40293 B17856.107;42839 B17856.192;42851 B17856.109;43502 B17856.193;46340 B17856.182;47127 B17856.112;47131 B17856.113;47239 B17856.114;44545 B17856.115;46175 B17856.116;46180 B17856.117;47304 B17856.165;46971 B17856.119;47569 B17856.166;47574 B17856.183;47723 B17856.122;46999 B17856.123;47569 B17856.194;47590 B17856.125;47723 B17856.195;47746 B17856.184;47823 B17856.128;47826 B17856.129;47857 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-705863) 67108864, degreeTerms% "15761 1;15765 -1;31263 -1;34659 -1;34663 -1;36770 -1;40293 -1;42839 -2;42851 -1;43502 -2;40274 -1;42845 -1;46340 -1;47127 -1;47131 -1;47239 -1;44545 -1;46175 -1;46180 -1;47304 -1;46999 -1;47569 -2;47590 -1;47723 -2;46971 -1;47574 -1;47746 -1;47823 -1;47826 -1;47857 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15765 B17856.191;31263 B17856.99;34659 B17856.100;34663 B17856.101;36770 B17856.102;40274 B17856.103;42839 B17856.164;42845 B17856.181;43502 B17856.106;40293 B17856.107;42839 B17856.192;42851 B17856.109;43502 B17856.193;46340 B17856.182;47127 B17856.112;47131 B17856.113;47239 B17856.114;44545 B17856.115;46175 B17856.116;46180 B17856.117;47304 B17856.165;46971 B17856.119;47569 B17856.166;47574 B17856.183;47723 B17856.122;46999 B17856.123;47569 B17856.194;47590 B17856.125;47723 B17856.195;47746 B17856.184;47823 B17856.128;47826 B17856.129;47857 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-584833) 67108864, degreeTerms% "15761 1;15764 -1;31285 -1;34663 -2;36770 -1;40321 -2;42845 -2;42851 -2;43502 -2;46359 -1;47131 -2;47239 -1;44570 -1;46180 -2;47304 -1;47023 -2;47574 -2;47590 -2;47723 -2;47768 -1;47826 -2;47857 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15764 B17856.131;31285 B17856.132;34663 B17856.101;34663 B17856.196;36770 B17856.102;40321 B17856.134;42845 B17856.181;42851 B17856.135;43502 B17856.106;40321 B17856.197;42851 B17856.109;42845 B17856.198;43502 B17856.193;46359 B17856.138;47131 B17856.113;47131 B17856.199;47239 B17856.114;44570 B17856.140;46180 B17856.117;46180 B17856.200;47304 B17856.165;47023 B17856.142;47574 B17856.183;47590 B17856.143;47723 B17856.122;47023 B17856.201;47590 B17856.125;47574 B17856.202;47723 B17856.195;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-803501) 67108864, degreeTerms% "15761 1;15763 -1;37987 -1;40274 -1;40293 -1;42839 -1;40321 -1;42845 -1;42851 -1;43502 -1;44582 -1;46340 -2;47127 -1;46359 -1;47131 -2;47239 -1;44689 -1;46971 -1;46999 -1;47569 -1;47023 -1;47574 -1;47590 -1;47723 -1;47173 -1;47746 -2;47823 -1;47768 -1;47826 -2;47857 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15763 B17856.191;37987 B17856.149;40274 B17856.103;40293 B17856.150;42839 B17856.164;40321 B17856.134;42845 B17856.181;42851 B17856.135;43502 B17856.106;44582 B17856.151;46340 B17856.182;46340 B17856.204;47127 B17856.112;46359 B17856.138;47131 B17856.113;47131 B17856.199;47239 B17856.114;44689 B17856.153;46971 B17856.119;46999 B17856.154;47569 B17856.166;47023 B17856.142;47574 B17856.183;47590 B17856.143;47723 B17856.122;47173 B17856.155;47746 B17856.184;47746 B17856.205;47823 B17856.128;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-803501) 67108864, degreeTerms% "15761 1;15763 -1;37987 -1;40293 -1;40274 -1;42839 -1;40321 -1;42851 -1;42845 -1;43502 -1;44582 -1;46340 -2;47127 -1;46359 -1;47131 -2;47239 -1;44689 -1;46999 -1;46971 -1;47569 -1;47023 -1;47590 -1;47574 -1;47723 -1;47173 -1;47746 -2;47823 -1;47768 -1;47826 -2;47857 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15763 B17856.191;37987 B17856.149;40274 B17856.103;40293 B17856.150;42839 B17856.164;40321 B17856.134;42845 B17856.181;42851 B17856.135;43502 B17856.106;44582 B17856.151;46340 B17856.182;46340 B17856.204;47127 B17856.112;46359 B17856.138;47131 B17856.113;47131 B17856.199;47239 B17856.114;44689 B17856.153;46971 B17856.119;46999 B17856.154;47569 B17856.166;47023 B17856.142;47574 B17856.183;47590 B17856.143;47723 B17856.122;47173 B17856.155;47746 B17856.184;47746 B17856.205;47823 B17856.128;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-156969) 16777216, degreeTerms% "15761 1;15762 -1;43700 -1;44545 -2;46175 -1;44570 -1;46180 -2;47304 -1;44689 -2;46971 -2;46999 -2;47569 -2;47023 -2;47574 -2;47590 -2;47723 -2;47173 -1;47746 -2;47823 -1;47768 -1;47826 -2;47857 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15762 B17856.131;43700 B17856.157;44545 B17856.115;44545 B17856.206;46175 B17856.116;44570 B17856.140;46180 B17856.117;46180 B17856.200;47304 B17856.165;44689 B17856.153;46971 B17856.119;46999 B17856.154;47569 B17856.166;47023 B17856.142;47574 B17856.183;47590 B17856.143;47723 B17856.122;44689 B17856.207;46999 B17856.123;46971 B17856.160;47569 B17856.194;47023 B17856.201;47590 B17856.125;47574 B17856.202;47723 B17856.195;47173 B17856.155;47746 B17856.184;47746 B17856.205;47823 B17856.128;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-78569) 4194304, degreeTerms% "15766 1;15772 -1;31264 -1;34660 -1;34664 -1;36771 -1;40275 -1;42840 -1;42846 -1;43503 -1;40298 -1;42850 -1;42853 -1;43510 -1;46343 -1;47129 -1;47132 -1;47240 -1;44541 -1;46155 -1;46177 -1;47303 -1;46968 -1;47567 -1;47573 -1;47722 -1;47002 -1;47581 -1;47591 -1;47730 -1;47748 -1;47824 -1;47827 -1;47858 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15772 B17856.131;31264 B17856.99;34660 B17856.100;34664 B17856.101;36771 B17856.102;40275 B17856.103;42840 B17856.164;42846 B17856.181;43503 B17856.106;40298 B17856.107;42850 B17856.169;42853 B17856.109;43510 B17856.110;46343 B17856.182;47129 B17856.112;47132 B17856.113;47240 B17856.114;44541 B17856.115;46155 B17856.208;46177 B17856.117;47303 B17856.165;46968 B17856.119;47567 B17856.166;47573 B17856.183;47722 B17856.122;47002 B17856.123;47581 B17856.194;47591 B17856.125;47730 B17856.167;47748 B17856.184;47824 B17856.128;47827 B17856.129;47858 B17856.130"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2335411) 67108864, degreeTerms% "15766 1;15771 -1;31269 -1;34660 -1;34670 -1;36771 -1;40301 -1;42840 -1;42858 -1;43503 -1;40305 -1;42850 -1;42861 -1;43510 -1;46347 -1;47129 -1;47146 -1;47240 -1;44525 -1;46155 -1;46159 -1;47303 -1;46976 -1;47567 -1;47582 -1;47722 -1;46982 -1;47581 -1;47586 -1;47730 -1;47754 -1;47824 -1;47831 -1;47858 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15771 B17856.131;31269 B17856.162;34660 B17856.100;34670 B17856.133;36771 B17856.102;40301 B17856.150;42840 B17856.164;42858 B17856.187;43503 B17856.106;40305 B17856.163;42850 B17856.169;42861 B17856.198;43510 B17856.110;46347 B17856.189;47129 B17856.112;47146 B17856.139;47240 B17856.114;44525 B17856.158;46155 B17856.208;46159 B17856.141;47303 B17856.165;46976 B17856.154;47567 B17856.166;47582 B17856.188;47722 B17856.122;46982 B17856.160;47581 B17856.194;47586 B17856.202;47730 B17856.167;47754 B17856.190;47824 B17856.128;47831 B17856.147;47858 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1544813) 67108864, degreeTerms% "15766 1;15770 -1;31286 -1;34664 -1;34670 -1;36771 -1;40322 -1;42846 -1;42858 -1;43503 -1;40338 -1;42853 -1;42861 -1;43510 -1;46360 -1;47132 -1;47146 -1;47240 -1;44558 -1;46177 -1;46159 -1;47303 -1;47019 -1;47573 -1;47582 -1;47722 -1;47040 -1;47591 -1;47586 -1;47730 -1;47769 -1;47827 -1;47831 -1;47858 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15770 B17856.131;31286 B17856.132;34664 B17856.101;34670 B17856.133;36771 B17856.102;40322 B17856.134;42846 B17856.181;42858 B17856.187;43503 B17856.106;40338 B17856.136;42853 B17856.109;42861 B17856.198;43510 B17856.110;46360 B17856.138;47132 B17856.113;47146 B17856.139;47240 B17856.114;44558 B17856.209;46177 B17856.117;46159 B17856.141;47303 B17856.165;47019 B17856.142;47573 B17856.183;47582 B17856.188;47722 B17856.122;47040 B17856.201;47591 B17856.125;47586 B17856.202;47730 B17856.167;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-780507) 33554432, degreeTerms% "15766 1;15769 -1;37988 -1;40275 -1;40301 -1;42840 -1;40322 -1;42846 -1;42858 -1;43503 -1;44587 -1;46343 -1;46347 -1;47129 -1;46360 -1;47132 -1;47146 -1;47240 -1;44684 -1;46968 -1;46976 -1;47567 -1;47019 -1;47573 -1;47582 -1;47722 -1;47176 -1;47748 -1;47754 -1;47824 -1;47769 -1;47827 -1;47831 -1;47858 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15769 B17856.131;37988 B17856.149;40275 B17856.103;40301 B17856.150;42840 B17856.164;40322 B17856.134;42846 B17856.181;42858 B17856.187;43503 B17856.106;44587 B17856.151;46343 B17856.182;46347 B17856.189;47129 B17856.112;46360 B17856.138;47132 B17856.113;47146 B17856.139;47240 B17856.114;44684 B17856.153;46968 B17856.119;46976 B17856.154;47567 B17856.166;47019 B17856.142;47573 B17856.183;47582 B17856.188;47722 B17856.122;47176 B17856.155;47748 B17856.184;47754 B17856.190;47824 B17856.128;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-895255) 33554432, degreeTerms% "15766 1;15768 -1;38007 -1;40298 -1;40305 -1;42850 -1;40338 -1;42853 -1;42861 -1;43510 -1;44587 -1;46343 -1;46347 -1;47129 -1;46360 -1;47132 -1;47146 -1;47240 -1;44707 -1;47002 -1;46982 -1;47581 -1;47040 -1;47591 -1;47586 -1;47730 -1;47176 -1;47748 -1;47754 -1;47824 -1;47769 -1;47827 -1;47831 -1;47858 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15768 B17856.131;38007 B17856.168;40298 B17856.107;40305 B17856.163;42850 B17856.169;40338 B17856.136;42853 B17856.109;42861 B17856.198;43510 B17856.110;44587 B17856.151;46343 B17856.182;46347 B17856.189;47129 B17856.112;46360 B17856.138;47132 B17856.113;47146 B17856.139;47240 B17856.114;44707 B17856.207;47002 B17856.123;46982 B17856.160;47581 B17856.194;47040 B17856.201;47591 B17856.125;47586 B17856.202;47730 B17856.167;47176 B17856.155;47748 B17856.184;47754 B17856.190;47824 B17856.128;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-213453) 8388608, degreeTerms% "15766 1;15767 -1;43686 -1;44541 -1;44525 -1;46155 -1;44558 -1;46177 -1;46159 -1;47303 -1;44684 -1;46968 -1;46976 -1;47567 -1;47019 -1;47573 -1;47582 -1;47722 -1;44707 -1;47002 -1;46982 -1;47581 -1;47040 -1;47591 -1;47586 -1;47730 -1;47176 -1;47748 -1;47754 -1;47824 -1;47769 -1;47827 -1;47831 -1;47858 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15767 B17856.131;43686 B17856.210;44541 B17856.115;44525 B17856.158;46155 B17856.208;44558 B17856.209;46177 B17856.117;46159 B17856.141;47303 B17856.165;44684 B17856.153;46968 B17856.119;46976 B17856.154;47567 B17856.166;47019 B17856.142;47573 B17856.183;47582 B17856.188;47722 B17856.122;44707 B17856.207;47002 B17856.123;46982 B17856.160;47581 B17856.194;47040 B17856.201;47591 B17856.125;47586 B17856.202;47730 B17856.167;47176 B17856.155;47748 B17856.184;47754 B17856.190;47824 B17856.128;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2050863) 67108864, degreeTerms% "15773 1;15778 -1;31265 -1;34665 -2;36772 -1;40271 -1;42843 -2;43504 -1;40294 -1;42852 -2;43511 -1;46337 -1;47133 -2;47241 -1;44546 -1;46181 -2;47305 -1;46966 -1;47572 -2;47725 -1;47000 -1;47592 -2;47733 -1;47743 -1;47828 -2;47859 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15778 B17856.131;31265 B17856.99;34665 B17856.100;34665 B17856.101;36772 B17856.102;40271 B17856.103;42843 B17856.164;42843 B17856.181;43504 B17856.106;40294 B17856.107;42852 B17856.169;42852 B17856.185;43511 B17856.110;46337 B17856.182;47133 B17856.112;47133 B17856.113;47241 B17856.114;44546 B17856.115;46181 B17856.116;46181 B17856.117;47305 B17856.165;46966 B17856.119;47572 B17856.166;47572 B17856.183;47725 B17856.122;47000 B17856.123;47592 B17856.170;47592 B17856.186;47733 B17856.167;47743 B17856.184;47828 B17856.128;47828 B17856.129;47859 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1189833) 67108864, degreeTerms% "15773 1;15777 -1;31287 -1;34665 -1;34681 -1;36772 -1;40316 -1;42843 -1;42864 -1;43504 -1;40326 -1;42852 -1;42868 -1;43511 -1;46352 -1;47133 -1;47153 -1;47241 -1;44571 -1;46181 -1;46197 -1;47305 -1;47016 -1;47572 -1;47596 -1;47725 -1;47029 -1;47592 -1;47604 -1;47733 -1;47760 -1;47828 -1;47840 -1;47859 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15777 B17856.161;31287 B17856.162;34665 B17856.100;34681 B17856.133;36772 B17856.102;40316 B17856.150;42843 B17856.164;42864 B17856.187;43504 B17856.106;40326 B17856.163;42852 B17856.169;42868 B17856.137;43511 B17856.110;46352 B17856.189;47133 B17856.112;47153 B17856.139;47241 B17856.114;44571 B17856.158;46181 B17856.116;46197 B17856.141;47305 B17856.165;47016 B17856.154;47572 B17856.166;47596 B17856.188;47725 B17856.122;47029 B17856.160;47592 B17856.170;47604 B17856.145;47733 B17856.167;47760 B17856.190;47828 B17856.128;47840 B17856.147;47859 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1189833) 67108864, degreeTerms% "15773 1;15777 -1;31287 -1;34665 -1;34681 -1;36772 -1;40316 -1;42843 -1;42864 -1;43504 -1;40326 -1;42852 -1;42868 -1;43511 -1;46352 -1;47133 -1;47153 -1;47241 -1;44571 -1;46181 -1;46197 -1;47305 -1;47016 -1;47572 -1;47596 -1;47725 -1;47029 -1;47592 -1;47604 -1;47733 -1;47760 -1;47828 -1;47840 -1;47859 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-391355) 67108864, degreeTerms% "15773 1;15776 -1;37981 -1;40271 -1;40316 -2;42843 -2;42864 -1;43504 -1;44574 -1;46337 -1;46352 -2;47133 -2;47153 -1;47241 -1;44681 -1;46966 -1;47016 -2;47572 -2;47596 -1;47725 -1;47164 -1;47743 -1;47760 -2;47828 -2;47840 -1;47859 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15776 B17856.131;37981 B17856.149;40271 B17856.103;40316 B17856.150;42843 B17856.164;40316 B17856.134;42843 B17856.181;42864 B17856.187;43504 B17856.106;44574 B17856.151;46337 B17856.182;46352 B17856.189;47133 B17856.112;46352 B17856.171;47133 B17856.113;47153 B17856.139;47241 B17856.114;44681 B17856.153;46966 B17856.119;47016 B17856.154;47572 B17856.166;47016 B17856.142;47572 B17856.183;47596 B17856.188;47725 B17856.122;47164 B17856.155;47743 B17856.184;47760 B17856.190;47828 B17856.128;47760 B17856.172;47828 B17856.129;47840 B17856.147;47859 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1651551) 67108864, degreeTerms% "15773 1;15775 -1;37992 -1;40294 -1;40326 -2;42852 -2;42868 -1;43511 -1;44574 -1;46337 -1;46352 -2;47133 -2;47153 -1;47241 -1;44695 -1;47000 -1;47029 -2;47592 -2;47604 -1;47733 -1;47164 -1;47743 -1;47760 -2;47828 -2;47840 -1;47859 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15775 B17856.131;37992 B17856.168;40294 B17856.107;40326 B17856.163;42852 B17856.169;40326 B17856.136;42852 B17856.185;42868 B17856.137;43511 B17856.110;44574 B17856.151;46337 B17856.182;46352 B17856.189;47133 B17856.112;46352 B17856.171;47133 B17856.113;47153 B17856.139;47241 B17856.114;44695 B17856.159;47000 B17856.123;47029 B17856.160;47592 B17856.170;47029 B17856.144;47592 B17856.186;47604 B17856.145;47733 B17856.167;47164 B17856.155;47743 B17856.184;47760 B17856.190;47828 B17856.128;47760 B17856.172;47828 B17856.129;47840 B17856.147;47859 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1496131) 67108864, degreeTerms% "15773 1;15774 -1;43701 -1;44546 -1;44571 -2;46181 -2;46197 -1;47305 -1;44681 -1;46966 -1;47016 -2;47572 -2;47596 -1;47725 -1;44695 -1;47000 -1;47029 -2;47592 -2;47604 -1;47733 -1;47164 -1;47743 -1;47760 -2;47828 -2;47840 -1;47859 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15774 B17856.131;43701 B17856.157;44546 B17856.115;44571 B17856.158;46181 B17856.116;44571 B17856.140;46181 B17856.117;46197 B17856.141;47305 B17856.165;44681 B17856.153;46966 B17856.119;47016 B17856.154;47572 B17856.166;47016 B17856.142;47572 B17856.183;47596 B17856.188;47725 B17856.122;44695 B17856.159;47000 B17856.123;47029 B17856.160;47592 B17856.170;47029 B17856.144;47592 B17856.186;47604 B17856.145;47733 B17856.167;47164 B17856.155;47743 B17856.184;47760 B17856.190;47828 B17856.128;47760 B17856.172;47828 B17856.129;47840 B17856.147;47859 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-431317) 16777216, degreeTerms% "15779 1;15783 -1;31266 -1;34666 -2;36773 -1;40299 -2;42854 -4;43513 -2;46344 -1;47144 -2;47243 -1;44518 -1;46149 -2;47299 -1;46972 -2;47576 -4;47727 -2;47751 -1;47829 -2;47860 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15783 B17856.131;31266 B17856.99;34666 B17856.100;34666 B17856.101;36773 B17856.102;40299 B17856.103;42854 B17856.164;42854 B17856.181;43513 B17856.106;40299 B17856.107;42854 B17856.169;42854 B17856.185;43513 B17856.110;46344 B17856.182;47144 B17856.112;47144 B17856.113;47243 B17856.114;44518 B17856.115;46149 B17856.116;46149 B17856.117;47299 B17856.118;46972 B17856.119;47576 B17856.166;47576 B17856.183;47727 B17856.122;46972 B17856.123;47576 B17856.170;47576 B17856.186;47727 B17856.126;47751 B17856.184;47829 B17856.128;47829 B17856.129;47860 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-416589) 16777216, degreeTerms% "15779 1;15782 -1;31288 -1;34666 -1;34682 -1;36773 -1;40339 -2;42854 -2;42870 -2;43513 -2;46361 -1;47144 -1;47156 -1;47243 -1;44553 -1;46149 -1;46188 -1;47299 -1;47035 -2;47576 -2;47598 -2;47727 -2;47771 -1;47829 -1;47841 -1;47860 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15782 B17856.161;31288 B17856.162;34666 B17856.100;34682 B17856.133;36773 B17856.102;40339 B17856.150;42854 B17856.164;42870 B17856.135;43513 B17856.106;40339 B17856.163;42854 B17856.169;42870 B17856.137;43513 B17856.110;46361 B17856.152;47144 B17856.112;47156 B17856.139;47243 B17856.114;44553 B17856.158;46149 B17856.116;46188 B17856.141;47299 B17856.118;47035 B17856.154;47576 B17856.166;47598 B17856.143;47727 B17856.122;47035 B17856.160;47576 B17856.170;47598 B17856.145;47727 B17856.126;47771 B17856.156;47829 B17856.128;47841 B17856.147;47860 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-416589) 16777216, degreeTerms% "15779 1;15782 -1;31288 -1;34666 -1;34682 -1;36773 -1;40339 -2;42854 -2;42870 -2;43513 -2;46361 -1;47144 -1;47156 -1;47243 -1;44553 -1;46149 -1;46188 -1;47299 -1;47035 -2;47576 -2;47598 -2;47727 -2;47771 -1;47829 -1;47841 -1;47860 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (222135) 16777216, degreeTerms% "15779 1;15781 -1;38008 -1;40299 -1;40339 -2;42854 -2;42870 -1;43513 -1;44596 -1;46344 -1;46361 -2;47144 -2;47156 -1;47243 -1;44701 -1;46972 -1;47035 -2;47576 -2;47598 -1;47727 -1;47185 -1;47751 -1;47771 -2;47829 -2;47841 -1;47860 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15781 B17856.148;38008 B17856.149;40299 B17856.103;40339 B17856.150;42854 B17856.164;40339 B17856.134;42854 B17856.181;42870 B17856.135;43513 B17856.106;44596 B17856.151;46344 B17856.182;46361 B17856.152;47144 B17856.112;46361 B17856.138;47144 B17856.113;47156 B17856.139;47243 B17856.114;44701 B17856.153;46972 B17856.119;47035 B17856.154;47576 B17856.166;47035 B17856.142;47576 B17856.183;47598 B17856.143;47727 B17856.122;47185 B17856.155;47751 B17856.184;47771 B17856.156;47829 B17856.128;47771 B17856.146;47829 B17856.129;47841 B17856.147;47860 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (222135) 16777216, degreeTerms% "15779 1;15781 -1;38008 -1;40299 -1;40339 -2;42854 -2;42870 -1;43513 -1;44596 -1;46344 -1;46361 -2;47144 -2;47156 -1;47243 -1;44701 -1;46972 -1;47035 -2;47576 -2;47598 -1;47727 -1;47185 -1;47751 -1;47771 -2;47829 -2;47841 -1;47860 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1296637) 33554432, degreeTerms% "15779 1;15780 -1;43680 -1;44518 -1;44553 -2;46149 -2;46188 -1;47299 -1;44701 -2;46972 -2;47035 -4;47576 -4;47598 -2;47727 -2;47185 -1;47751 -1;47771 -2;47829 -2;47841 -1;47860 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15780 B17856.131;43680 B17856.157;44518 B17856.115;44553 B17856.158;46149 B17856.116;44553 B17856.140;46149 B17856.117;46188 B17856.141;47299 B17856.118;44701 B17856.153;46972 B17856.119;47035 B17856.154;47576 B17856.166;47035 B17856.142;47576 B17856.183;47598 B17856.143;47727 B17856.122;44701 B17856.159;46972 B17856.123;47035 B17856.160;47576 B17856.170;47035 B17856.144;47576 B17856.186;47598 B17856.145;47727 B17856.126;47185 B17856.155;47751 B17856.184;47771 B17856.156;47829 B17856.128;47771 B17856.146;47829 B17856.129;47841 B17856.147;47860 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1204891) 67108864, degreeTerms% "15784 1;15788 -1;31270 -1;34668 -1;34671 -1;36775 -1;40306 -2;42856 -2;42862 -2;43514 -2;46350 -1;47145 -1;47147 -1;47244 -1;44522 -1;46153 -1;46157 -1;47302 -1;46979 -2;47579 -2;47585 -2;47729 -2;47756 -1;47830 -1;47832 -1;47861 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15788 B17856.98;31270 B17856.99;34668 B17856.100;34671 B17856.101;36775 B17856.102;40306 B17856.103;42856 B17856.164;42862 B17856.181;43514 B17856.106;40306 B17856.107;42856 B17856.169;42862 B17856.185;43514 B17856.110;46350 B17856.182;47145 B17856.112;47147 B17856.113;47244 B17856.114;44522 B17856.115;46153 B17856.116;46157 B17856.117;47302 B17856.118;46979 B17856.119;47579 B17856.166;47585 B17856.183;47729 B17856.122;46979 B17856.123;47579 B17856.170;47585 B17856.186;47729 B17856.126;47756 B17856.184;47830 B17856.128;47832 B17856.129;47861 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1204891) 67108864, degreeTerms% "15784 1;15788 -1;31270 -1;34668 -1;34671 -1;36775 -1;40306 -2;42856 -2;42862 -2;43514 -2;46350 -1;47145 -1;47147 -1;47244 -1;44522 -1;46153 -1;46157 -1;47302 -1;46979 -2;47579 -2;47585 -2;47729 -2;47756 -1;47830 -1;47832 -1;47861 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1908613) 67108864, degreeTerms% "15784 1;15787 -1;31289 -1;34671 -2;36775 -1;40340 -2;42862 -4;43514 -2;46362 -1;47147 -2;47244 -1;44554 -1;46157 -2;47302 -1;47036 -2;47585 -4;47729 -2;47772 -1;47832 -2;47861 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15787 B17856.131;31289 B17856.132;34671 B17856.101;34671 B17856.133;36775 B17856.102;40340 B17856.134;42862 B17856.181;42862 B17856.187;43514 B17856.106;40340 B17856.136;42862 B17856.185;42862 B17856.198;43514 B17856.110;46362 B17856.138;47147 B17856.113;47147 B17856.139;47244 B17856.114;44554 B17856.140;46157 B17856.117;46157 B17856.141;47302 B17856.118;47036 B17856.142;47585 B17856.183;47585 B17856.188;47729 B17856.122;47036 B17856.144;47585 B17856.186;47585 B17856.202;47729 B17856.126;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1479849) 67108864, degreeTerms% "15784 1;15786 -1;38009 -1;40306 -2;42856 -1;40340 -1;42862 -2;43514 -1;44597 -1;46350 -2;47145 -1;46362 -1;47147 -2;47244 -1;44702 -1;46979 -2;47579 -1;47036 -1;47585 -2;47729 -1;47186 -1;47756 -2;47830 -1;47772 -1;47832 -2;47861 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15786 B17856.148;38009 B17856.149;40306 B17856.103;40306 B17856.150;42856 B17856.164;40340 B17856.134;42862 B17856.181;42862 B17856.187;43514 B17856.106;44597 B17856.151;46350 B17856.182;46350 B17856.189;47145 B17856.112;46362 B17856.138;47147 B17856.113;47147 B17856.139;47244 B17856.114;44702 B17856.153;46979 B17856.119;46979 B17856.154;47579 B17856.166;47036 B17856.142;47585 B17856.183;47585 B17856.188;47729 B17856.122;47186 B17856.155;47756 B17856.184;47756 B17856.190;47830 B17856.128;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1479849) 67108864, degreeTerms% "15784 1;15786 -1;38009 -1;40306 -2;42856 -1;40340 -1;42862 -2;43514 -1;44597 -1;46350 -2;47145 -1;46362 -1;47147 -2;47244 -1;44702 -1;46979 -2;47579 -1;47036 -1;47585 -2;47729 -1;47186 -1;47756 -2;47830 -1;47772 -1;47832 -2;47861 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15786 B17856.148;38009 B17856.149;40306 B17856.103;40306 B17856.150;42856 B17856.164;40340 B17856.134;42862 B17856.181;42862 B17856.187;43514 B17856.106;44597 B17856.151;46350 B17856.182;46350 B17856.189;47145 B17856.112;46362 B17856.138;47147 B17856.113;47147 B17856.139;47244 B17856.114;44702 B17856.153;46979 B17856.119;46979 B17856.154;47579 B17856.166;47036 B17856.142;47585 B17856.183;47585 B17856.188;47729 B17856.122;47186 B17856.155;47756 B17856.184;47756 B17856.190;47830 B17856.128;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2068479) 67108864, degreeTerms% "15784 1;15785 -1;43681 -1;44522 -2;46153 -1;44554 -1;46157 -2;47302 -1;44702 -2;46979 -4;47579 -2;47036 -2;47585 -4;47729 -2;47186 -1;47756 -2;47830 -1;47772 -1;47832 -2;47861 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15785 B17856.131;43681 B17856.157;44522 B17856.115;44522 B17856.158;46153 B17856.116;44554 B17856.140;46157 B17856.117;46157 B17856.141;47302 B17856.118;44702 B17856.153;46979 B17856.119;46979 B17856.154;47579 B17856.166;47036 B17856.142;47585 B17856.183;47585 B17856.188;47729 B17856.122;44702 B17856.159;46979 B17856.123;46979 B17856.160;47579 B17856.170;47036 B17856.144;47585 B17856.186;47585 B17856.202;47729 B17856.126;47186 B17856.155;47756 B17856.184;47756 B17856.190;47830 B17856.128;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1903265) 67108864, degreeTerms% "15789 1;15793 -1;31271 -1;34672 -2;36777 -1;40302 -2;42859 -4;43515 -2;46346 -1;47148 -2;47245 -1;44526 -1;46160 -2;47306 -1;46977 -2;47584 -4;47732 -2;47753 -1;47833 -2;47862 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15793 B17856.131;31271 B17856.99;34672 B17856.100;34672 B17856.101;36777 B17856.102;40302 B17856.103;42859 B17856.164;42859 B17856.181;43515 B17856.106;40302 B17856.107;42859 B17856.169;42859 B17856.185;43515 B17856.110;46346 B17856.182;47148 B17856.112;47148 B17856.113;47245 B17856.114;44526 B17856.115;46160 B17856.116;46160 B17856.117;47306 B17856.118;46977 B17856.119;47584 B17856.166;47584 B17856.183;47732 B17856.122;46977 B17856.123;47584 B17856.170;47584 B17856.186;47732 B17856.126;47753 B17856.184;47833 B17856.128;47833 B17856.129;47862 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-867511) 67108864, degreeTerms% "15789 1;15792 -1;31290 -1;34672 -1;34683 -1;36777 -1;40327 -2;42859 -2;42869 -2;43515 -2;46355 -1;47148 -1;47157 -1;47245 -1;44559 -1;46160 -1;46191 -1;47306 -1;47026 -2;47584 -2;47601 -2;47732 -2;47762 -1;47833 -1;47843 -1;47862 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15792 B17856.161;31290 B17856.162;34672 B17856.100;34683 B17856.133;36777 B17856.102;40327 B17856.150;42859 B17856.164;42869 B17856.187;43515 B17856.106;40327 B17856.163;42859 B17856.169;42869 B17856.198;43515 B17856.110;46355 B17856.189;47148 B17856.112;47157 B17856.139;47245 B17856.114;44559 B17856.158;46160 B17856.116;46191 B17856.141;47306 B17856.118;47026 B17856.154;47584 B17856.166;47601 B17856.143;47732 B17856.122;47026 B17856.160;47584 B17856.170;47601 B17856.145;47732 B17856.126;47762 B17856.190;47833 B17856.128;47843 B17856.147;47862 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-867511) 67108864, degreeTerms% "15789 1;15792 -1;31290 -1;34672 -1;34683 -1;36777 -1;40327 -2;42859 -2;42869 -2;43515 -2;46355 -1;47148 -1;47157 -1;47245 -1;44559 -1;46160 -1;46191 -1;47306 -1;47026 -2;47584 -2;47601 -2;47732 -2;47762 -1;47833 -1;47843 -1;47862 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-104835) 8388608, degreeTerms% "15789 1;15791 -1;37993 -1;40302 -1;40327 -2;42859 -2;42869 -1;43515 -1;44577 -1;46346 -1;46355 -2;47148 -2;47157 -1;47245 -1;44692 -1;46977 -1;47026 -2;47584 -2;47601 -1;47732 -1;47166 -1;47753 -1;47762 -2;47833 -2;47843 -1;47862 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15791 B17856.148;37993 B17856.149;40302 B17856.103;40327 B17856.150;42859 B17856.164;40327 B17856.134;42859 B17856.181;42869 B17856.187;43515 B17856.106;44577 B17856.151;46346 B17856.182;46355 B17856.189;47148 B17856.112;46355 B17856.171;47148 B17856.113;47157 B17856.139;47245 B17856.114;44692 B17856.153;46977 B17856.119;47026 B17856.154;47584 B17856.166;47026 B17856.142;47584 B17856.183;47601 B17856.143;47732 B17856.122;47166 B17856.155;47753 B17856.184;47762 B17856.190;47833 B17856.128;47762 B17856.172;47833 B17856.129;47843 B17856.147;47862 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-104835) 8388608, degreeTerms% "15789 1;15791 -1;37993 -1;40302 -1;40327 -2;42859 -2;42869 -1;43515 -1;44577 -1;46346 -1;46355 -2;47148 -2;47157 -1;47245 -1;44692 -1;46977 -1;47026 -2;47584 -2;47601 -1;47732 -1;47166 -1;47753 -1;47762 -2;47833 -2;47843 -1;47862 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-315785) 33554432, degreeTerms% "15789 1;15790 -1;43687 -1;44526 -1;44559 -2;46160 -2;46191 -1;47306 -1;44692 -2;46977 -2;47026 -4;47584 -4;47601 -2;47732 -2;47166 -1;47753 -1;47762 -2;47833 -2;47843 -1;47862 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15790 B17856.131;43687 B17856.157;44526 B17856.115;44559 B17856.158;46160 B17856.116;44559 B17856.140;46160 B17856.117;46191 B17856.141;47306 B17856.118;44692 B17856.153;46977 B17856.119;47026 B17856.154;47584 B17856.166;47026 B17856.142;47584 B17856.183;47601 B17856.143;47732 B17856.122;44692 B17856.159;46977 B17856.123;47026 B17856.160;47584 B17856.170;47026 B17856.144;47584 B17856.186;47601 B17856.145;47732 B17856.126;47166 B17856.155;47753 B17856.184;47762 B17856.190;47833 B17856.128;47762 B17856.172;47833 B17856.129;47843 B17856.147;47862 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15794 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-822923) 33554432, degreeTerms% "15794 1;15797 -1;31291 -1;34684 -2;36778 -1;40323 -2;42866 -4;43516 -2;46351 -1;47159 -2;47246 -1;44572 -1;46198 -2;47307 -1;47024 -2;47603 -4;47736 -2;47759 -1;47844 -2;47863 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15797 B17856.211;31291 B17856.99;34684 B17856.100;34684 B17856.101;36778 B17856.102;40323 B17856.103;42866 B17856.164;42866 B17856.181;43516 B17856.106;40323 B17856.107;42866 B17856.169;42866 B17856.185;43516 B17856.110;46351 B17856.182;47159 B17856.112;47159 B17856.113;47246 B17856.114;44572 B17856.115;46198 B17856.116;46198 B17856.117;47307 B17856.165;47024 B17856.119;47603 B17856.166;47603 B17856.183;47736 B17856.122;47024 B17856.123;47603 B17856.170;47603 B17856.186;47736 B17856.126;47759 B17856.184;47844 B17856.128;47844 B17856.129;47863 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-822923) 33554432, degreeTerms% "15794 1;15797 -1;31291 -1;34684 -2;36778 -1;40323 -2;42866 -4;43516 -2;46351 -1;47159 -2;47246 -1;44572 -1;46198 -2;47307 -1;47024 -2;47603 -4;47736 -2;47759 -1;47844 -2;47863 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (-822923) 33554432, degreeTerms% "15794 1;15797 -1;31291 -1;34684 -2;36778 -1;40323 -2;42866 -4;43516 -2;46351 -1;47159 -2;47246 -1;44572 -1;46198 -2;47307 -1;47024 -2;47603 -4;47736 -2;47759 -1;47844 -2;47863 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15794 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1113825) 67108864, degreeTerms% "15794 1;15796 -1;37989 -1;40323 -3;42866 -3;43516 -1;44573 -1;46351 -3;47159 -3;47246 -1;44690 -1;47024 -3;47603 -3;47736 -1;47163 -1;47759 -3;47844 -3;47863 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15796 B17856.148;37989 B17856.149;40323 B17856.103;40323 B17856.150;42866 B17856.164;40323 B17856.134;42866 B17856.181;42866 B17856.187;43516 B17856.106;44573 B17856.151;46351 B17856.182;46351 B17856.189;47159 B17856.112;46351 B17856.171;47159 B17856.113;47159 B17856.139;47246 B17856.114;44690 B17856.153;47024 B17856.119;47024 B17856.154;47603 B17856.166;47024 B17856.142;47603 B17856.183;47603 B17856.188;47736 B17856.122;47163 B17856.155;47759 B17856.184;47759 B17856.190;47844 B17856.128;47759 B17856.172;47844 B17856.129;47844 B17856.147;47863 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1113825) 67108864, degreeTerms% "15794 1;15796 -1;37989 -1;40323 -3;42866 -3;43516 -1;44573 -1;46351 -3;47159 -3;47246 -1;44690 -1;47024 -3;47603 -3;47736 -1;47163 -1;47759 -3;47844 -3;47863 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15794 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-823185) 33554432, degreeTerms% "15794 1;15795 -1;43702 -1;44572 -3;46198 -3;47307 -1;44690 -2;47024 -6;47603 -6;47736 -2;47163 -1;47759 -3;47844 -3;47863 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15795 B17856.131;43702 B17856.157;44572 B17856.115;44572 B17856.158;46198 B17856.116;44572 B17856.140;46198 B17856.117;46198 B17856.141;47307 B17856.165;44690 B17856.153;47024 B17856.119;47024 B17856.154;47603 B17856.166;47024 B17856.142;47603 B17856.183;47603 B17856.188;47736 B17856.122;44690 B17856.159;47024 B17856.123;47024 B17856.160;47603 B17856.170;47024 B17856.144;47603 B17856.186;47603 B17856.202;47736 B17856.126;47163 B17856.155;47759 B17856.184;47759 B17856.190;47844 B17856.128;47759 B17856.172;47844 B17856.129;47844 B17856.147;47863 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-773879) 67108864, degreeTerms% "15798 1;15801 -1;36964 -1;37816 -1;40656 -1;43269 -2;40662 -1;43280 -1;43602 -1;40671 -2;43289 -2;46574 -2;47505 -4;46583 -2;47521 -2;47776 -2;43305 -1;43607 -1;47539 -1;47784 -2;47543 -1;47794 -1;47870 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15801 B17856.212;36964 B17856.213;37816 B17856.214;40656 B17856.215;43269 B17856.216;40662 B17856.217;43280 B17856.218;43269 B17856.219;43602 B17856.220;40671 B17856.221;43289 B17856.222;46574 B17856.223;47505 B17856.224;46583 B17856.225;47521 B17856.226;47505 B17856.227;47776 B17856.228;40671 B17856.229;43289 B17856.230;46574 B17856.231;47505 B17856.232;46583 B17856.233;47521 B17856.234;47505 B17856.235;47776 B17856.236;43305 B17856.237;43607 B17856.238;47539 B17856.239;47784 B17856.240;47543 B17856.241;47794 B17856.242;47784 B17856.243;47870 B17856.244"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "15798 1;15800 -1;36976 -1;37816 -1;40662 -1;43269 -1;40687 -1;43280 -2;43602 -1;40689 -2;43289 -2;46583 -2;47505 -2;46598 -2;47521 -4;47776 -2;43312 -1;43607 -1;47543 -1;47784 -1;47551 -1;47794 -2;47870 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15800 B17856.212;36976 B17856.245;37816 B17856.214;40662 B17856.246;43269 B17856.216;40687 B17856.247;43280 B17856.218;43280 B17856.248;43602 B17856.220;40689 B17856.249;43289 B17856.222;46583 B17856.250;47505 B17856.224;46598 B17856.251;47521 B17856.226;47521 B17856.252;47776 B17856.228;40689 B17856.253;43289 B17856.230;46583 B17856.254;47505 B17856.232;46598 B17856.255;47521 B17856.234;47521 B17856.256;47776 B17856.236;43312 B17856.257;43607 B17856.238;47543 B17856.258;47784 B17856.240;47551 B17856.259;47794 B17856.242;47794 B17856.260;47870 B17856.244"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18032
end
