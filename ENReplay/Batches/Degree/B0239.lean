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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15168
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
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
namespace EN.Certificate.ReplayDegreeRows.Rows15296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1112829) 67108864, degreeTerms% "13024 1;13026 -1;25884 -1;28639 -1;29248 -1;33512 -1;32687 -1;35390 -1;38948 -1;39604 -1;33119 -1;38437 -1;36018 -1;39995 -1;43968 -1;44082 -1;44333 -1;44471 -1;37271 -1;41055 -1;41546 -1;45259 -1;41258 -1;41722 -1;45454 -1;45560 -1;42058 -1;45685 -1;42936 -1;45773 -1;45811 -1;45883 -1;45955 -1;46039 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13026 B15168.74;25884 B15168.33;28639 B15168.34;29248 B15168.35;33512 B15168.36;32687 B15168.5;35390 B15168.6;38948 B15168.75;39604 B15168.8;33119 B15168.37;38437 B15168.38;36018 B15168.39;39995 B15168.40;43968 B15168.13;44082 B15168.14;44333 B15168.76;44471 B15168.16;37271 B15168.41;41055 B15168.42;41546 B15168.43;45259 B15168.44;41258 B15168.21;41722 B15168.22;45454 B15168.23;45560 B15168.24;42058 B15168.67;45685 B15168.46;42936 B15168.47;45773 B15168.48;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-210703) 16777216, degreeTerms% "13024 1;13025 -1;30455 -1;32417 -1;38485 -1;44864 -1;32899 -1;35534 -1;44919 -1;45004 -1;37271 -2;41055 -2;41546 -2;45259 -2;41258 -2;41722 -2;45454 -2;45560 -2;42058 -1;45685 -1;42936 -1;45773 -1;45811 -1;45883 -1;45955 -1;46039 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13025 B15168.0;30455 B15168.57;32417 B15168.58;38485 B15168.59;44864 B15168.60;32899 B15168.17;35534 B15168.18;44919 B15168.19;45004 B15168.20;37271 B15168.41;41055 B15168.42;41546 B15168.43;45259 B15168.44;41258 B15168.21;41722 B15168.22;45454 B15168.23;45560 B15168.24;37271 B15168.53;41055 B15168.54;41546 B15168.70;45259 B15168.56;41258 B15168.25;41722 B15168.26;45454 B15168.27;45560 B15168.28;42058 B15168.67;45685 B15168.46;42936 B15168.47;45773 B15168.48;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1382263) 67108864, degreeTerms% "13030 1;13033 -1;22396 -1;23837 -1;25451 -1;32958 -2;28720 -2;33674 -2;35219 -2;39605 -4;38622 -1;40475 -1;44084 -1;44472 -2;31674 -1;44823 -1;44926 -1;38954 -2;45171 -2;45347 -2;44339 -1;45823 -1;46070 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13033 B15168.79;22396 B15168.80;23837 B15168.81;25451 B15168.82;32958 B15168.83;28720 B15168.84;33674 B15168.85;35219 B15168.86;39605 B15168.87;28720 B15168.88;33674 B15168.89;35219 B15168.90;39605 B15168.91;38622 B15168.92;40475 B15168.93;44084 B15168.94;44472 B15168.95;31674 B15168.96;44823 B15168.97;32958 B15168.98;44926 B15168.99;38954 B15168.100;45171 B15168.101;39605 B15168.102;45347 B15168.103;38954 B15168.104;45171 B15168.105;39605 B15168.106;45347 B15168.107;44339 B15168.108;45823 B15168.109;44472 B15168.110;46070 B15168.111"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-798823) 33554432, degreeTerms% "13030 1;13031 -1;23262 -1;23837 -1;31674 -1;32958 -1;31753 -2;33674 -2;38954 -2;39605 -2;39925 -1;40475 -1;44339 -1;44472 -1;43854 -1;44823 -2;44926 -1;45108 -2;45171 -4;45347 -2;45774 -1;45823 -2;46070 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13031 B15168.79;23262 B15168.112;23837 B15168.81;31674 B15168.113;32958 B15168.83;31753 B15168.114;33674 B15168.85;38954 B15168.115;39605 B15168.87;31753 B15168.116;33674 B15168.89;38954 B15168.117;39605 B15168.91;39925 B15168.118;40475 B15168.93;44339 B15168.119;44472 B15168.95;43854 B15168.120;44823 B15168.97;44823 B15168.121;44926 B15168.99;45108 B15168.122;45171 B15168.101;45171 B15168.123;45347 B15168.103;45108 B15168.124;45171 B15168.105;45171 B15168.125;45347 B15168.107;45774 B15168.126;45823 B15168.109;45823 B15168.127;46070 B15168.111"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1382263) 67108864, degreeTerms% "13030 1;13033 -1;22396 -1;25451 -1;31674 -1;32958 -2;28720 -2;35219 -2;38954 -2;39605 -4;38622 -1;44084 -1;44339 -1;44472 -2;23837 -1;44823 -1;44926 -1;33674 -2;45171 -2;45347 -2;40475 -1;45823 -1;46070 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13033 B15168.79;22396 B15168.80;23837 B15168.81;25451 B15168.82;32958 B15168.83;28720 B15168.84;33674 B15168.85;35219 B15168.86;39605 B15168.87;28720 B15168.88;33674 B15168.89;35219 B15168.90;39605 B15168.91;38622 B15168.92;40475 B15168.93;44084 B15168.94;44472 B15168.95;31674 B15168.96;44823 B15168.97;32958 B15168.98;44926 B15168.99;38954 B15168.100;45171 B15168.101;39605 B15168.102;45347 B15168.103;38954 B15168.104;45171 B15168.105;39605 B15168.106;45347 B15168.107;44339 B15168.108;45823 B15168.109;44472 B15168.110;46070 B15168.111"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (187433) 67108864, degreeTerms% "13030 1;13032 -1;26048 -1;28720 -2;31753 -2;33674 -2;35219 -1;38954 -2;39605 -2;37030 -1;38622 -2;39925 -2;40475 -2;44084 -1;44339 -2;44472 -2;45108 -1;45171 -2;45347 -1;45774 -1;45823 -2;46070 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13032 B15168.128;26048 B15168.129;28720 B15168.84;31753 B15168.114;33674 B15168.85;28720 B15168.130;35219 B15168.86;38954 B15168.115;39605 B15168.87;37030 B15168.131;38622 B15168.92;39925 B15168.118;40475 B15168.93;38622 B15168.132;44084 B15168.94;44339 B15168.119;44472 B15168.95;31753 B15168.133;38954 B15168.100;45108 B15168.122;45171 B15168.101;33674 B15168.134;39605 B15168.102;45171 B15168.123;45347 B15168.103;39925 B15168.135;44339 B15168.108;45774 B15168.126;45823 B15168.109;40475 B15168.136;44472 B15168.110;45823 B15168.127;46070 B15168.111"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (187433) 67108864, degreeTerms% "13030 1;13032 -1;26048 -1;28720 -2;31753 -2;33674 -2;35219 -1;38954 -2;39605 -2;37030 -1;38622 -2;39925 -2;40475 -2;44084 -1;44339 -2;44472 -2;45108 -1;45171 -2;45347 -1;45774 -1;45823 -2;46070 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-798823) 33554432, degreeTerms% "13030 1;13031 -1;23262 -1;31674 -1;43854 -1;44823 -2;23837 -1;32958 -1;44926 -1;31753 -2;38954 -2;45108 -2;45171 -4;33674 -2;39605 -2;45347 -2;39925 -1;44339 -1;45774 -1;45823 -2;40475 -1;44472 -1;46070 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13031 B15168.79;23262 B15168.112;23837 B15168.81;31674 B15168.113;32958 B15168.83;31753 B15168.114;33674 B15168.85;38954 B15168.115;39605 B15168.87;31753 B15168.116;33674 B15168.89;38954 B15168.117;39605 B15168.91;39925 B15168.118;40475 B15168.93;44339 B15168.119;44472 B15168.95;43854 B15168.120;44823 B15168.97;44823 B15168.121;44926 B15168.99;45108 B15168.122;45171 B15168.101;45171 B15168.123;45347 B15168.103;45108 B15168.124;45171 B15168.105;45171 B15168.125;45347 B15168.107;45774 B15168.126;45823 B15168.109;45823 B15168.127;46070 B15168.111"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1653375) 67108864, degreeTerms% "13034 1;13040 -1;22397 -1;23838 -1;25452 -1;32959 -1;28710 -1;33663 -1;35220 -1;39606 -1;28721 -1;33675 -1;35222 -1;39608 -1;38612 -1;40468 -1;44085 -1;44474 -1;31675 -1;44824 -1;32965 -1;44927 -1;38961 -1;45172 -1;39613 -1;45348 -1;38963 -1;45175 -1;39615 -1;45351 -1;44346 -1;45824 -1;44480 -1;46071 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13040 B15168.137;22397 B15168.80;23838 B15168.81;25452 B15168.82;32959 B15168.83;28710 B15168.84;33663 B15168.85;35220 B15168.86;39606 B15168.87;28721 B15168.88;33675 B15168.89;35222 B15168.90;39608 B15168.91;38612 B15168.92;40468 B15168.93;44085 B15168.94;44474 B15168.95;31675 B15168.96;44824 B15168.97;32965 B15168.98;44927 B15168.99;38961 B15168.100;45172 B15168.101;39613 B15168.102;45348 B15168.103;38963 B15168.104;45175 B15168.105;39615 B15168.106;45351 B15168.107;44346 B15168.108;45824 B15168.109;44480 B15168.110;46071 B15168.111"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-378595) 16777216, degreeTerms% "13034 1;13039 -1;23263 -1;23838 -1;31677 -1;32959 -1;31749 -1;33663 -1;38955 -1;39606 -1;31754 -1;33675 -1;38956 -1;39608 -1;39918 -1;40468 -1;44340 -1;44474 -1;43855 -1;44824 -1;44826 -1;44927 -1;45109 -1;45172 -1;45176 -1;45348 -1;45111 -1;45175 -1;45178 -1;45351 -1;45775 -1;45824 -1;45831 -1;46071 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13039 B15168.137;23263 B15168.112;23838 B15168.81;31677 B15168.113;32959 B15168.83;31749 B15168.114;33663 B15168.85;38955 B15168.115;39606 B15168.87;31754 B15168.116;33675 B15168.89;38956 B15168.117;39608 B15168.91;39918 B15168.118;40468 B15168.93;44340 B15168.119;44474 B15168.95;43855 B15168.120;44824 B15168.97;44826 B15168.121;44927 B15168.99;45109 B15168.122;45172 B15168.101;45176 B15168.123;45348 B15168.103;45111 B15168.124;45175 B15168.105;45178 B15168.125;45351 B15168.107;45775 B15168.126;45824 B15168.109;45831 B15168.127;46071 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-441573) 16777216, degreeTerms% "13034 1;13038 -1;22402 -1;25452 -1;31677 -1;32959 -1;28724 -1;35220 -1;38955 -1;39606 -1;28729 -1;35222 -1;38956 -1;39608 -1;38628 -1;44085 -1;44340 -1;44474 -1;23842 -1;32965 -1;44826 -1;44927 -1;33681 -1;39613 -1;45176 -1;45348 -1;33684 -1;39615 -1;45178 -1;45351 -1;40482 -1;44480 -1;45831 -1;46071 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13038 B15168.137;22402 B15168.138;25452 B15168.82;31677 B15168.113;32959 B15168.83;28724 B15168.130;35220 B15168.86;38955 B15168.115;39606 B15168.87;28729 B15168.139;35222 B15168.90;38956 B15168.117;39608 B15168.91;38628 B15168.132;44085 B15168.94;44340 B15168.119;44474 B15168.95;23842 B15168.140;32965 B15168.98;44826 B15168.121;44927 B15168.99;33681 B15168.134;39613 B15168.102;45176 B15168.123;45348 B15168.103;33684 B15168.141;39615 B15168.106;45178 B15168.125;45351 B15168.107;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-885307) 33554432, degreeTerms% "13034 1;13037 -1;26031 -1;28710 -1;31749 -1;33663 -1;28724 -1;35220 -1;38955 -1;39606 -1;37021 -1;38612 -1;39918 -1;40468 -1;38628 -1;44085 -1;44340 -1;44474 -1;31756 -1;38961 -1;45109 -1;45172 -1;33681 -1;39613 -1;45176 -1;45348 -1;39928 -1;44346 -1;45775 -1;45824 -1;40482 -1;44480 -1;45831 -1;46071 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13037 B15168.137;26031 B15168.129;28710 B15168.84;31749 B15168.114;33663 B15168.85;28724 B15168.130;35220 B15168.86;38955 B15168.115;39606 B15168.87;37021 B15168.131;38612 B15168.92;39918 B15168.118;40468 B15168.93;38628 B15168.132;44085 B15168.94;44340 B15168.119;44474 B15168.95;31756 B15168.133;38961 B15168.100;45109 B15168.122;45172 B15168.101;33681 B15168.134;39613 B15168.102;45176 B15168.123;45348 B15168.103;39928 B15168.135;44346 B15168.108;45775 B15168.126;45824 B15168.109;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-333987) 67108864, degreeTerms% "13034 1;13036 -1;26050 -1;28721 -1;31754 -1;33675 -1;28729 -1;35222 -1;38956 -1;39608 -1;37021 -1;38612 -1;39918 -1;40468 -1;38628 -1;44085 -1;44340 -1;44474 -1;31759 -1;38963 -1;45111 -1;45175 -1;33684 -1;39615 -1;45178 -1;45351 -1;39928 -1;44346 -1;45775 -1;45824 -1;40482 -1;44480 -1;45831 -1;46071 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13036 B15168.137;26050 B15168.142;28721 B15168.88;31754 B15168.116;33675 B15168.89;28729 B15168.139;35222 B15168.90;38956 B15168.117;39608 B15168.91;37021 B15168.131;38612 B15168.92;39918 B15168.118;40468 B15168.93;38628 B15168.132;44085 B15168.94;44340 B15168.119;44474 B15168.95;31759 B15168.143;38963 B15168.104;45111 B15168.124;45175 B15168.105;33684 B15168.141;39615 B15168.106;45178 B15168.125;45351 B15168.107;39928 B15168.135;44346 B15168.108;45775 B15168.126;45824 B15168.109;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-380721) 8388608, degreeTerms% "13034 1;13035 -1;23265 -1;31675 -1;43855 -1;44824 -1;23842 -1;32965 -1;44826 -1;44927 -1;31756 -1;38961 -1;45109 -1;45172 -1;33681 -1;39613 -1;45176 -1;45348 -1;31759 -1;38963 -1;45111 -1;45175 -1;33684 -1;39615 -1;45178 -1;45351 -1;39928 -1;44346 -1;45775 -1;45824 -1;40482 -1;44480 -1;45831 -1;46071 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13035 B15168.137;23265 B15168.144;31675 B15168.96;43855 B15168.120;44824 B15168.97;23842 B15168.140;32965 B15168.98;44826 B15168.121;44927 B15168.99;31756 B15168.133;38961 B15168.100;45109 B15168.122;45172 B15168.101;33681 B15168.134;39613 B15168.102;45176 B15168.123;45348 B15168.103;31759 B15168.143;38963 B15168.104;45111 B15168.124;45175 B15168.105;33684 B15168.141;39615 B15168.106;45178 B15168.125;45351 B15168.107;39928 B15168.135;44346 B15168.108;45775 B15168.126;45824 B15168.109;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-478049) 67108864, degreeTerms% "13041 1;13046 -1;22398 -1;23839 -1;25453 -1;32961 -1;28722 -2;33677 -2;35221 -2;39609 -2;38624 -1;40477 -1;44086 -1;44475 -1;31653 -1;44825 -1;32962 -1;44929 -1;38958 -2;45174 -2;39610 -2;45350 -2;44342 -1;45825 -1;44476 -1;46072 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13046 B15168.137;22398 B15168.80;23839 B15168.81;25453 B15168.82;32961 B15168.83;28722 B15168.84;33677 B15168.85;35221 B15168.86;39609 B15168.87;28722 B15168.88;33677 B15168.89;35221 B15168.90;39609 B15168.91;38624 B15168.92;40477 B15168.93;44086 B15168.94;44475 B15168.95;31653 B15168.96;44825 B15168.97;32962 B15168.98;44929 B15168.99;38958 B15168.100;45174 B15168.101;39610 B15168.102;45350 B15168.103;38958 B15168.104;45174 B15168.105;39610 B15168.106;45350 B15168.107;44342 B15168.108;45825 B15168.109;44476 B15168.110;46072 B15168.111"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (226573) 33554432, degreeTerms% "13041 1;13045 -1;23264 -1;23839 -1;31678 -1;32961 -1;31755 -2;33677 -2;38957 -2;39609 -2;39926 -1;40477 -1;44341 -1;44475 -1;43844 -1;44825 -1;44827 -1;44929 -1;45110 -2;45174 -2;45177 -2;45350 -2;45776 -1;45825 -1;45829 -1;46072 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13045 B15168.137;23264 B15168.112;23839 B15168.81;31678 B15168.113;32961 B15168.83;31755 B15168.114;33677 B15168.85;38957 B15168.115;39609 B15168.87;31755 B15168.116;33677 B15168.89;38957 B15168.117;39609 B15168.91;39926 B15168.118;40477 B15168.93;44341 B15168.119;44475 B15168.95;43844 B15168.145;44825 B15168.97;44827 B15168.121;44929 B15168.99;45110 B15168.122;45174 B15168.101;45177 B15168.123;45350 B15168.103;45110 B15168.124;45174 B15168.105;45177 B15168.125;45350 B15168.107;45776 B15168.126;45825 B15168.109;45829 B15168.127;46072 B15168.111"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-87881) 33554432, degreeTerms% "13041 1;13044 -1;22400 -1;25453 -1;31678 -1;32961 -1;28727 -2;35221 -2;38957 -2;39609 -2;38625 -1;44086 -1;44341 -1;44475 -1;23840 -1;32962 -1;44827 -1;44929 -1;33678 -2;39610 -2;45177 -2;45350 -2;40478 -1;44476 -1;45829 -1;46072 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13044 B15168.137;22400 B15168.138;25453 B15168.82;31678 B15168.113;32961 B15168.83;28727 B15168.130;35221 B15168.86;38957 B15168.115;39609 B15168.87;28727 B15168.139;35221 B15168.90;38957 B15168.117;39609 B15168.91;38625 B15168.132;44086 B15168.94;44341 B15168.119;44475 B15168.95;23840 B15168.140;32962 B15168.98;44827 B15168.121;44929 B15168.99;33678 B15168.134;39610 B15168.102;45177 B15168.123;45350 B15168.103;33678 B15168.141;39610 B15168.106;45177 B15168.125;45350 B15168.107;40478 B15168.136;44476 B15168.110;45829 B15168.127;46072 B15168.111"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-195879) 67108864, degreeTerms% "13041 1;13043 -1;26049 -1;28722 -1;31755 -1;33677 -1;28727 -1;35221 -1;38957 -1;39609 -1;37031 -1;38624 -1;39926 -1;40477 -1;38625 -1;44086 -1;44341 -1;44475 -1;31734 -1;38958 -1;45110 -1;45174 -1;33678 -1;39610 -1;45177 -1;45350 -1;39896 -1;44342 -1;45776 -1;45825 -1;40478 -1;44476 -1;45829 -1;46072 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13043 B15168.128;26049 B15168.129;28722 B15168.84;31755 B15168.114;33677 B15168.85;28727 B15168.130;35221 B15168.86;38957 B15168.115;39609 B15168.87;37031 B15168.131;38624 B15168.92;39926 B15168.118;40477 B15168.93;38625 B15168.132;44086 B15168.94;44341 B15168.119;44475 B15168.95;31734 B15168.133;38958 B15168.100;45110 B15168.122;45174 B15168.101;33678 B15168.134;39610 B15168.102;45177 B15168.123;45350 B15168.103;39896 B15168.135;44342 B15168.108;45776 B15168.126;45825 B15168.109;40478 B15168.136;44476 B15168.110;45829 B15168.127;46072 B15168.111"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-195879) 67108864, degreeTerms% "13041 1;13043 -1;26049 -1;28722 -1;31755 -1;33677 -1;28727 -1;35221 -1;38957 -1;39609 -1;37031 -1;38624 -1;39926 -1;40477 -1;38625 -1;44086 -1;44341 -1;44475 -1;31734 -1;38958 -1;45110 -1;45174 -1;33678 -1;39610 -1;45177 -1;45350 -1;39896 -1;44342 -1;45776 -1;45825 -1;40478 -1;44476 -1;45829 -1;46072 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-34115) 8388608, degreeTerms% "13041 1;13042 -1;23244 -1;31653 -1;43844 -1;44825 -1;23840 -1;32962 -1;44827 -1;44929 -1;31734 -2;38958 -2;45110 -2;45174 -2;33678 -2;39610 -2;45177 -2;45350 -2;39896 -1;44342 -1;45776 -1;45825 -1;40478 -1;44476 -1;45829 -1;46072 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13042 B15168.137;23244 B15168.144;31653 B15168.96;43844 B15168.145;44825 B15168.97;23840 B15168.140;32962 B15168.98;44827 B15168.121;44929 B15168.99;31734 B15168.133;38958 B15168.100;45110 B15168.122;45174 B15168.101;33678 B15168.134;39610 B15168.102;45177 B15168.123;45350 B15168.103;31734 B15168.143;38958 B15168.104;45110 B15168.124;45174 B15168.105;33678 B15168.141;39610 B15168.106;45177 B15168.125;45350 B15168.107;39896 B15168.135;44342 B15168.108;45776 B15168.126;45825 B15168.109;40478 B15168.136;44476 B15168.110;45829 B15168.127;46072 B15168.111"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-114919) 67108864, degreeTerms% "13047 1;13050 -1;22401 -1;23841 -1;25455 -1;32964 -2;28728 -2;33680 -2;35224 -2;39612 -4;38626 -1;40480 -1;44087 -1;44478 -2;31661 -1;44829 -1;44932 -1;38960 -2;45183 -2;45355 -2;44344 -1;45830 -1;46073 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13050 B15168.79;22401 B15168.80;23841 B15168.81;25455 B15168.82;32964 B15168.83;28728 B15168.84;33680 B15168.85;35224 B15168.86;39612 B15168.87;28728 B15168.88;33680 B15168.89;35224 B15168.90;39612 B15168.91;38626 B15168.92;40480 B15168.93;44087 B15168.94;44478 B15168.95;31661 B15168.96;44829 B15168.97;32964 B15168.98;44932 B15168.99;38960 B15168.100;45183 B15168.101;39612 B15168.102;45355 B15168.103;38960 B15168.104;45183 B15168.105;39612 B15168.106;45355 B15168.107;44344 B15168.108;45830 B15168.109;44478 B15168.110;46073 B15168.111"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1182983) 67108864, degreeTerms% "13047 1;13048 -1;23251 -1;23841 -1;31661 -1;32964 -1;31744 -2;33680 -2;38960 -2;39612 -2;39911 -1;40480 -1;44344 -1;44478 -1;43837 -1;44829 -2;44932 -1;45115 -2;45183 -4;45355 -2;45779 -1;45830 -2;46073 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13048 B15168.79;23251 B15168.112;23841 B15168.81;31661 B15168.113;32964 B15168.83;31744 B15168.146;33680 B15168.85;38960 B15168.115;39612 B15168.87;31744 B15168.147;33680 B15168.89;38960 B15168.117;39612 B15168.91;39911 B15168.118;40480 B15168.93;44344 B15168.119;44478 B15168.95;43837 B15168.120;44829 B15168.97;44829 B15168.121;44932 B15168.99;45115 B15168.122;45183 B15168.101;45183 B15168.123;45355 B15168.103;45115 B15168.124;45183 B15168.105;45183 B15168.125;45355 B15168.107;45779 B15168.126;45830 B15168.109;45830 B15168.127;46073 B15168.111"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-114919) 67108864, degreeTerms% "13047 1;13050 -1;22401 -1;25455 -1;31661 -1;32964 -2;28728 -2;35224 -2;38960 -2;39612 -4;38626 -1;44087 -1;44344 -1;44478 -2;23841 -1;44829 -1;44932 -1;33680 -2;45183 -2;45355 -2;40480 -1;45830 -1;46073 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13050 B15168.79;22401 B15168.80;23841 B15168.81;25455 B15168.82;32964 B15168.83;28728 B15168.84;33680 B15168.85;35224 B15168.86;39612 B15168.87;28728 B15168.88;33680 B15168.89;35224 B15168.90;39612 B15168.91;38626 B15168.92;40480 B15168.93;44087 B15168.94;44478 B15168.95;31661 B15168.96;44829 B15168.97;32964 B15168.98;44932 B15168.99;38960 B15168.100;45183 B15168.101;39612 B15168.102;45355 B15168.103;38960 B15168.104;45183 B15168.105;39612 B15168.106;45355 B15168.107;44344 B15168.108;45830 B15168.109;44478 B15168.110;46073 B15168.111"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (108791) 33554432, degreeTerms% "13047 1;13049 -1;26051 -1;28728 -2;31744 -2;33680 -2;35224 -1;38960 -2;39612 -2;37032 -1;38626 -2;39911 -2;40480 -2;44087 -1;44344 -2;44478 -2;45115 -1;45183 -2;45355 -1;45779 -1;45830 -2;46073 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13049 B15168.128;26051 B15168.129;28728 B15168.84;31744 B15168.146;33680 B15168.85;28728 B15168.130;35224 B15168.86;38960 B15168.115;39612 B15168.87;37032 B15168.131;38626 B15168.92;39911 B15168.118;40480 B15168.93;38626 B15168.132;44087 B15168.94;44344 B15168.119;44478 B15168.95;31744 B15168.148;38960 B15168.100;45115 B15168.122;45183 B15168.101;33680 B15168.134;39612 B15168.102;45183 B15168.123;45355 B15168.103;39911 B15168.135;44344 B15168.108;45779 B15168.126;45830 B15168.109;40480 B15168.136;44478 B15168.110;45830 B15168.127;46073 B15168.111"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (108791) 33554432, degreeTerms% "13047 1;13049 -1;26051 -1;28728 -2;31744 -2;33680 -2;35224 -1;38960 -2;39612 -2;37032 -1;38626 -2;39911 -2;40480 -2;44087 -1;44344 -2;44478 -2;45115 -1;45183 -2;45355 -1;45779 -1;45830 -2;46073 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1182983) 67108864, degreeTerms% "13047 1;13048 -1;23251 -1;31661 -1;43837 -1;44829 -2;23841 -1;32964 -1;44932 -1;31744 -2;38960 -2;45115 -2;45183 -4;33680 -2;39612 -2;45355 -2;39911 -1;44344 -1;45779 -1;45830 -2;40480 -1;44478 -1;46073 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13048 B15168.79;23251 B15168.112;23841 B15168.81;31661 B15168.113;32964 B15168.83;31744 B15168.146;33680 B15168.85;38960 B15168.115;39612 B15168.87;31744 B15168.147;33680 B15168.89;38960 B15168.117;39612 B15168.91;39911 B15168.118;40480 B15168.93;44344 B15168.119;44478 B15168.95;43837 B15168.120;44829 B15168.97;44829 B15168.121;44932 B15168.99;45115 B15168.122;45183 B15168.101;45183 B15168.123;45355 B15168.103;45115 B15168.124;45183 B15168.105;45183 B15168.125;45355 B15168.107;45779 B15168.126;45830 B15168.109;45830 B15168.127;46073 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-29077) 8388608, degreeTerms% "13051 1;13054 -1;22403 -1;23843 -1;25456 -1;32967 -2;28725 -2;33682 -2;35223 -2;39617 -4;38627 -1;40481 -1;44088 -1;44482 -2;31679 -1;44828 -1;44930 -1;38965 -2;45180 -2;45353 -2;44348 -1;45832 -1;46074 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13054 B15168.79;22403 B15168.80;23843 B15168.81;25456 B15168.82;32967 B15168.83;28725 B15168.84;33682 B15168.85;35223 B15168.86;39617 B15168.87;28725 B15168.88;33682 B15168.89;35223 B15168.90;39617 B15168.91;38627 B15168.92;40481 B15168.93;44088 B15168.94;44482 B15168.95;31679 B15168.96;44828 B15168.97;32967 B15168.98;44930 B15168.99;38965 B15168.100;45180 B15168.101;39617 B15168.102;45353 B15168.103;38965 B15168.104;45180 B15168.105;39617 B15168.106;45353 B15168.107;44348 B15168.108;45832 B15168.109;44482 B15168.110;46074 B15168.111"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-467981) 33554432, degreeTerms% "13051 1;13052 -1;23266 -1;23843 -1;31679 -1;32967 -1;31757 -2;33682 -2;38965 -2;39617 -2;39927 -1;40481 -1;44348 -1;44482 -1;43856 -1;44828 -2;44930 -1;45113 -2;45180 -4;45353 -2;45780 -1;45832 -2;46074 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13052 B15168.79;23266 B15168.112;23843 B15168.81;31679 B15168.113;32967 B15168.83;31757 B15168.114;33682 B15168.85;38965 B15168.115;39617 B15168.87;31757 B15168.116;33682 B15168.89;38965 B15168.117;39617 B15168.91;39927 B15168.118;40481 B15168.93;44348 B15168.119;44482 B15168.95;43856 B15168.120;44828 B15168.97;44828 B15168.121;44930 B15168.99;45113 B15168.122;45180 B15168.101;45180 B15168.123;45353 B15168.103;45113 B15168.124;45180 B15168.105;45180 B15168.125;45353 B15168.107;45780 B15168.126;45832 B15168.109;45832 B15168.127;46074 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-29077) 8388608, degreeTerms% "13051 1;13054 -1;22403 -1;25456 -1;31679 -1;32967 -2;28725 -2;35223 -2;38965 -2;39617 -4;38627 -1;44088 -1;44348 -1;44482 -2;23843 -1;44828 -1;44930 -1;33682 -2;45180 -2;45353 -2;40481 -1;45832 -1;46074 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13054 B15168.79;22403 B15168.80;23843 B15168.81;25456 B15168.82;32967 B15168.83;28725 B15168.84;33682 B15168.85;35223 B15168.86;39617 B15168.87;28725 B15168.88;33682 B15168.89;35223 B15168.90;39617 B15168.91;38627 B15168.92;40481 B15168.93;44088 B15168.94;44482 B15168.95;31679 B15168.96;44828 B15168.97;32967 B15168.98;44930 B15168.99;38965 B15168.100;45180 B15168.101;39617 B15168.102;45353 B15168.103;38965 B15168.104;45180 B15168.105;39617 B15168.106;45353 B15168.107;44348 B15168.108;45832 B15168.109;44482 B15168.110;46074 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-9671) 2097152, degreeTerms% "13051 1;13053 -1;26039 -1;28725 -2;31757 -2;33682 -2;35223 -1;38965 -2;39617 -2;37012 -1;38627 -2;39927 -2;40481 -2;44088 -1;44348 -2;44482 -2;45113 -1;45180 -2;45353 -1;45780 -1;45832 -2;46074 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13053 B15168.128;26039 B15168.129;28725 B15168.84;31757 B15168.114;33682 B15168.85;28725 B15168.130;35223 B15168.86;38965 B15168.115;39617 B15168.87;37012 B15168.131;38627 B15168.92;39927 B15168.118;40481 B15168.93;38627 B15168.132;44088 B15168.94;44348 B15168.119;44482 B15168.95;31757 B15168.133;38965 B15168.100;45113 B15168.122;45180 B15168.101;33682 B15168.134;39617 B15168.102;45180 B15168.123;45353 B15168.103;39927 B15168.135;44348 B15168.108;45780 B15168.126;45832 B15168.109;40481 B15168.136;44482 B15168.110;45832 B15168.127;46074 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-9671) 2097152, degreeTerms% "13051 1;13053 -1;26039 -1;28725 -2;31757 -2;33682 -2;35223 -1;38965 -2;39617 -2;37012 -1;38627 -2;39927 -2;40481 -2;44088 -1;44348 -2;44482 -2;45113 -1;45180 -2;45353 -1;45780 -1;45832 -2;46074 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-467981) 33554432, degreeTerms% "13051 1;13052 -1;23266 -1;31679 -1;43856 -1;44828 -2;23843 -1;32967 -1;44930 -1;31757 -2;38965 -2;45113 -2;45180 -4;33682 -2;39617 -2;45353 -2;39927 -1;44348 -1;45780 -1;45832 -2;40481 -1;44482 -1;46074 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13052 B15168.79;23266 B15168.112;23843 B15168.81;31679 B15168.113;32967 B15168.83;31757 B15168.114;33682 B15168.85;38965 B15168.115;39617 B15168.87;31757 B15168.116;33682 B15168.89;38965 B15168.117;39617 B15168.91;39927 B15168.118;40481 B15168.93;44348 B15168.119;44482 B15168.95;43856 B15168.120;44828 B15168.97;44828 B15168.121;44930 B15168.99;45113 B15168.122;45180 B15168.101;45180 B15168.123;45353 B15168.103;45113 B15168.124;45180 B15168.105;45180 B15168.125;45353 B15168.107;45780 B15168.126;45832 B15168.109;45832 B15168.127;46074 B15168.111"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-991125) 67108864, degreeTerms% "13055 1;13061 -1;22404 -1;23844 -1;25457 -1;32968 -1;28709 -1;33662 -1;35225 -1;39618 -1;28730 -1;33685 -1;35239 -1;39641 -1;38610 -1;40466 -1;44089 -1;44483 -1;31680 -1;44831 -1;33009 -1;44933 -1;39017 -1;45184 -1;39681 -1;45356 -1;39026 -1;45217 -1;39690 -1;45389 -1;44391 -1;45833 -1;44512 -1;46075 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13061 B15168.137;22404 B15168.80;23844 B15168.81;25457 B15168.82;32968 B15168.83;28709 B15168.84;33662 B15168.85;35225 B15168.86;39618 B15168.87;28730 B15168.88;33685 B15168.89;35239 B15168.90;39641 B15168.91;38610 B15168.92;40466 B15168.93;44089 B15168.94;44483 B15168.95;31680 B15168.96;44831 B15168.97;33009 B15168.98;44933 B15168.99;39017 B15168.100;45184 B15168.101;39681 B15168.102;45356 B15168.103;39026 B15168.104;45217 B15168.105;39690 B15168.106;45389 B15168.107;44391 B15168.108;45833 B15168.109;44512 B15168.110;46075 B15168.111"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1229655) 67108864, degreeTerms% "13055 1;13060 -1;23267 -1;23844 -1;31691 -1;32968 -1;31748 -1;33662 -1;38966 -1;39618 -1;31760 -1;33685 -1;38977 -1;39641 -1;39916 -1;40466 -1;44349 -1;44483 -1;43857 -1;44831 -1;44848 -1;44933 -1;45108 -1;45184 -1;45226 -1;45356 -1;45122 -1;45217 -1;45241 -1;45389 -1;45781 -1;45833 -1;45880 -1;46075 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13060 B15168.137;23267 B15168.112;23844 B15168.81;31691 B15168.113;32968 B15168.83;31748 B15168.114;33662 B15168.85;38966 B15168.115;39618 B15168.87;31760 B15168.116;33685 B15168.89;38977 B15168.117;39641 B15168.91;39916 B15168.118;40466 B15168.93;44349 B15168.119;44483 B15168.95;43857 B15168.120;44831 B15168.97;44848 B15168.121;44933 B15168.99;45108 B15168.149;45184 B15168.101;45226 B15168.123;45356 B15168.103;45122 B15168.124;45217 B15168.105;45241 B15168.125;45389 B15168.107;45781 B15168.126;45833 B15168.109;45880 B15168.127;46075 B15168.111"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-469697) 33554432, degreeTerms% "13055 1;13059 -1;22431 -1;25457 -1;31691 -1;32968 -1;28754 -1;35225 -1;38966 -1;39618 -1;28774 -1;35239 -1;38977 -1;39641 -1;38655 -1;44089 -1;44349 -1;44483 -1;23867 -1;33009 -1;44848 -1;44933 -1;33730 -1;39681 -1;45226 -1;45356 -1;33739 -1;39690 -1;45241 -1;45389 -1;40500 -1;44512 -1;45880 -1;46075 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13059 B15168.137;22431 B15168.138;25457 B15168.82;31691 B15168.113;32968 B15168.83;28754 B15168.130;35225 B15168.86;38966 B15168.115;39618 B15168.87;28774 B15168.139;35239 B15168.90;38977 B15168.117;39641 B15168.91;38655 B15168.132;44089 B15168.94;44349 B15168.119;44483 B15168.95;23867 B15168.140;33009 B15168.98;44848 B15168.121;44933 B15168.99;33730 B15168.134;39681 B15168.102;45226 B15168.123;45356 B15168.103;33739 B15168.141;39690 B15168.106;45241 B15168.125;45389 B15168.107;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-574647) 33554432, degreeTerms% "13055 1;13058 -1;26027 -1;28709 -1;31748 -1;33662 -1;28754 -1;35225 -1;38966 -1;39618 -1;37015 -1;38610 -1;39916 -1;40466 -1;38655 -1;44089 -1;44349 -1;44483 -1;31753 -1;39017 -1;45108 -1;45184 -1;33730 -1;39681 -1;45226 -1;45356 -1;39937 -1;44391 -1;45781 -1;45833 -1;40500 -1;44512 -1;45880 -1;46075 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13058 B15168.137;26027 B15168.129;28709 B15168.84;31748 B15168.114;33662 B15168.85;28754 B15168.130;35225 B15168.86;38966 B15168.115;39618 B15168.87;37015 B15168.131;38610 B15168.92;39916 B15168.118;40466 B15168.93;38655 B15168.132;44089 B15168.94;44349 B15168.119;44483 B15168.95;31753 B15168.148;39017 B15168.100;45108 B15168.149;45184 B15168.101;33730 B15168.134;39681 B15168.102;45226 B15168.123;45356 B15168.103;39937 B15168.135;44391 B15168.108;45781 B15168.126;45833 B15168.109;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1016137) 67108864, degreeTerms% "13055 1;13057 -1;26057 -1;28730 -1;31760 -1;33685 -1;28774 -1;35239 -1;38977 -1;39641 -1;37015 -1;38610 -1;39916 -1;40466 -1;38655 -1;44089 -1;44349 -1;44483 -1;31768 -1;39026 -1;45122 -1;45217 -1;33739 -1;39690 -1;45241 -1;45389 -1;39937 -1;44391 -1;45781 -1;45833 -1;40500 -1;44512 -1;45880 -1;46075 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13057 B15168.137;26057 B15168.142;28730 B15168.88;31760 B15168.116;33685 B15168.89;28774 B15168.139;35239 B15168.90;38977 B15168.117;39641 B15168.91;37015 B15168.131;38610 B15168.92;39916 B15168.118;40466 B15168.93;38655 B15168.132;44089 B15168.94;44349 B15168.119;44483 B15168.95;31768 B15168.143;39026 B15168.104;45122 B15168.124;45217 B15168.105;33739 B15168.141;39690 B15168.106;45241 B15168.125;45389 B15168.107;39937 B15168.135;44391 B15168.108;45781 B15168.126;45833 B15168.109;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-653205) 33554432, degreeTerms% "13055 1;13056 -1;23276 -1;31680 -1;43857 -1;44831 -1;23867 -1;33009 -1;44848 -1;44933 -1;31753 -1;39017 -1;45108 -1;45184 -1;33730 -1;39681 -1;45226 -1;45356 -1;31768 -1;39026 -1;45122 -1;45217 -1;33739 -1;39690 -1;45241 -1;45389 -1;39937 -1;44391 -1;45781 -1;45833 -1;40500 -1;44512 -1;45880 -1;46075 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13056 B15168.137;23276 B15168.144;31680 B15168.96;43857 B15168.120;44831 B15168.97;23867 B15168.140;33009 B15168.98;44848 B15168.121;44933 B15168.99;31753 B15168.148;39017 B15168.100;45108 B15168.149;45184 B15168.101;33730 B15168.134;39681 B15168.102;45226 B15168.123;45356 B15168.103;31768 B15168.143;39026 B15168.104;45122 B15168.124;45217 B15168.105;33739 B15168.141;39690 B15168.106;45241 B15168.125;45389 B15168.107;39937 B15168.135;44391 B15168.108;45781 B15168.126;45833 B15168.109;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-905997) 33554432, degreeTerms% "13062 1;13067 -1;22405 -1;23845 -1;25458 -1;32969 -1;28711 -2;33664 -2;35227 -2;39620 -2;38611 -1;40467 -1;44090 -1;44484 -1;31681 -1;44833 -1;33010 -1;44936 -1;39019 -2;45187 -2;39683 -2;45359 -2;44392 -1;45834 -1;44513 -1;46076 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13067 B15168.137;22405 B15168.80;23845 B15168.81;25458 B15168.82;32969 B15168.83;28711 B15168.84;33664 B15168.85;35227 B15168.86;39620 B15168.87;28711 B15168.88;33664 B15168.89;35227 B15168.90;39620 B15168.91;38611 B15168.92;40467 B15168.93;44090 B15168.94;44484 B15168.95;31681 B15168.96;44833 B15168.97;33010 B15168.98;44936 B15168.99;39019 B15168.100;45187 B15168.101;39683 B15168.102;45359 B15168.103;39019 B15168.104;45187 B15168.105;39683 B15168.106;45359 B15168.107;44392 B15168.108;45834 B15168.109;44513 B15168.110;46076 B15168.111"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1851355) 67108864, degreeTerms% "13062 1;13066 -1;23268 -1;23845 -1;31692 -1;32969 -1;31750 -2;33664 -2;38967 -2;39620 -2;39917 -1;40467 -1;44350 -1;44484 -1;43858 -1;44833 -1;44850 -1;44936 -1;45111 -2;45187 -2;45228 -2;45359 -2;45782 -1;45834 -1;45881 -1;46076 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13066 B15168.137;23268 B15168.112;23845 B15168.81;31692 B15168.113;32969 B15168.83;31750 B15168.114;33664 B15168.85;38967 B15168.115;39620 B15168.87;31750 B15168.116;33664 B15168.89;38967 B15168.117;39620 B15168.91;39917 B15168.118;40467 B15168.93;44350 B15168.119;44484 B15168.95;43858 B15168.120;44833 B15168.97;44850 B15168.121;44936 B15168.99;45111 B15168.149;45187 B15168.101;45228 B15168.123;45359 B15168.103;45111 B15168.150;45187 B15168.105;45228 B15168.125;45359 B15168.107;45782 B15168.126;45834 B15168.109;45881 B15168.127;46076 B15168.111"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-442685) 16777216, degreeTerms% "13062 1;13065 -1;22432 -1;25458 -1;31692 -1;32969 -1;28759 -2;35227 -2;38967 -2;39620 -2;38657 -1;44090 -1;44350 -1;44484 -1;23868 -1;33010 -1;44850 -1;44936 -1;33733 -2;39683 -2;45228 -2;45359 -2;40502 -1;44513 -1;45881 -1;46076 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13065 B15168.137;22432 B15168.138;25458 B15168.82;31692 B15168.113;32969 B15168.83;28759 B15168.130;35227 B15168.86;38967 B15168.115;39620 B15168.87;28759 B15168.139;35227 B15168.90;38967 B15168.117;39620 B15168.91;38657 B15168.132;44090 B15168.94;44350 B15168.119;44484 B15168.95;23868 B15168.140;33010 B15168.98;44850 B15168.121;44936 B15168.99;33733 B15168.134;39683 B15168.102;45228 B15168.123;45359 B15168.103;33733 B15168.141;39683 B15168.106;45228 B15168.125;45359 B15168.107;40502 B15168.136;44513 B15168.110;45881 B15168.127;46076 B15168.111"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1509865) 67108864, degreeTerms% "13062 1;13064 -1;26033 -1;28711 -1;31750 -1;33664 -1;28759 -1;35227 -1;38967 -1;39620 -1;37018 -1;38611 -1;39917 -1;40467 -1;38657 -1;44090 -1;44350 -1;44484 -1;31759 -1;39019 -1;45111 -1;45187 -1;33733 -1;39683 -1;45228 -1;45359 -1;39939 -1;44392 -1;45782 -1;45834 -1;40502 -1;44513 -1;45881 -1;46076 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13064 B15168.128;26033 B15168.129;28711 B15168.84;31750 B15168.114;33664 B15168.85;28759 B15168.130;35227 B15168.86;38967 B15168.115;39620 B15168.87;37018 B15168.131;38611 B15168.92;39917 B15168.118;40467 B15168.93;38657 B15168.132;44090 B15168.94;44350 B15168.119;44484 B15168.95;31759 B15168.148;39019 B15168.100;45111 B15168.149;45187 B15168.101;33733 B15168.134;39683 B15168.102;45228 B15168.123;45359 B15168.103;39939 B15168.135;44392 B15168.108;45782 B15168.126;45834 B15168.109;40502 B15168.136;44513 B15168.110;45881 B15168.127;46076 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1509865) 67108864, degreeTerms% "13062 1;13064 -1;26033 -1;28711 -1;31750 -1;33664 -1;28759 -1;35227 -1;38967 -1;39620 -1;37018 -1;38611 -1;39917 -1;40467 -1;38657 -1;44090 -1;44350 -1;44484 -1;31759 -1;39019 -1;45111 -1;45187 -1;33733 -1;39683 -1;45228 -1;45359 -1;39939 -1;44392 -1;45782 -1;45834 -1;40502 -1;44513 -1;45881 -1;46076 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1397869) 67108864, degreeTerms% "13062 1;13063 -1;23277 -1;31681 -1;43858 -1;44833 -1;23868 -1;33010 -1;44850 -1;44936 -1;31759 -2;39019 -2;45111 -2;45187 -2;33733 -2;39683 -2;45228 -2;45359 -2;39939 -1;44392 -1;45782 -1;45834 -1;40502 -1;44513 -1;45881 -1;46076 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13063 B15168.137;23277 B15168.144;31681 B15168.96;43858 B15168.120;44833 B15168.97;23868 B15168.140;33010 B15168.98;44850 B15168.121;44936 B15168.99;31759 B15168.148;39019 B15168.100;45111 B15168.149;45187 B15168.101;33733 B15168.134;39683 B15168.102;45228 B15168.123;45359 B15168.103;31759 B15168.151;39019 B15168.104;45111 B15168.150;45187 B15168.105;33733 B15168.141;39683 B15168.106;45228 B15168.125;45359 B15168.107;39939 B15168.135;44392 B15168.108;45782 B15168.126;45834 B15168.109;40502 B15168.136;44513 B15168.110;45881 B15168.127;46076 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (441603) 67108864, degreeTerms% "13068 1;13074 -1;22406 -1;23846 -1;25459 -1;32971 -1;28712 -1;33666 -1;35226 -1;39621 -1;28731 -1;33687 -1;35234 -1;39642 -1;38614 -1;40469 -1;44091 -1;44485 -1;31654 -1;44832 -1;32997 -1;44935 -1;38999 -1;45186 -1;39663 -1;45358 -1;39001 -1;45208 -1;39665 -1;45381 -1;44373 -1;45835 -1;44502 -1;46077 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13074 B15168.137;22406 B15168.80;23846 B15168.81;25459 B15168.82;32971 B15168.83;28712 B15168.84;33666 B15168.85;35226 B15168.86;39621 B15168.87;28731 B15168.88;33687 B15168.89;35234 B15168.90;39642 B15168.91;38614 B15168.92;40469 B15168.93;44091 B15168.94;44485 B15168.95;31654 B15168.96;44832 B15168.97;32997 B15168.98;44935 B15168.99;38999 B15168.100;45186 B15168.101;39663 B15168.102;45358 B15168.103;39001 B15168.104;45208 B15168.105;39665 B15168.106;45381 B15168.107;44373 B15168.108;45835 B15168.109;44502 B15168.110;46077 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (124635) 16777216, degreeTerms% "13068 1;13073 -1;23269 -1;23846 -1;31693 -1;32971 -1;31751 -1;33666 -1;38968 -1;39621 -1;31761 -1;33687 -1;38978 -1;39642 -1;39919 -1;40469 -1;44351 -1;44485 -1;43846 -1;44832 -1;44849 -1;44935 -1;45110 -1;45186 -1;45227 -1;45358 -1;45117 -1;45208 -1;45235 -1;45381 -1;45783 -1;45835 -1;45875 -1;46077 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13073 B15168.137;23269 B15168.112;23846 B15168.81;31693 B15168.113;32971 B15168.83;31751 B15168.114;33666 B15168.85;38968 B15168.115;39621 B15168.87;31761 B15168.116;33687 B15168.89;38978 B15168.117;39642 B15168.91;39919 B15168.118;40469 B15168.93;44351 B15168.119;44485 B15168.95;43846 B15168.145;44832 B15168.97;44849 B15168.121;44935 B15168.99;45110 B15168.149;45186 B15168.101;45227 B15168.123;45358 B15168.103;45117 B15168.124;45208 B15168.105;45235 B15168.125;45381 B15168.107;45783 B15168.126;45835 B15168.109;45875 B15168.127;46077 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-406945) 16777216, degreeTerms% "13068 1;13072 -1;22426 -1;25459 -1;31693 -1;32971 -1;28757 -1;35226 -1;38968 -1;39621 -1;28771 -1;35234 -1;38978 -1;39642 -1;38646 -1;44091 -1;44351 -1;44485 -1;23861 -1;32997 -1;44849 -1;44935 -1;33715 -1;39663 -1;45227 -1;45358 -1;33718 -1;39665 -1;45235 -1;45381 -1;40493 -1;44502 -1;45875 -1;46077 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13072 B15168.137;22426 B15168.138;25459 B15168.82;31693 B15168.113;32971 B15168.83;28757 B15168.130;35226 B15168.86;38968 B15168.115;39621 B15168.87;28771 B15168.139;35234 B15168.90;38978 B15168.117;39642 B15168.91;38646 B15168.132;44091 B15168.94;44351 B15168.119;44485 B15168.95;23861 B15168.140;32997 B15168.98;44849 B15168.121;44935 B15168.99;33715 B15168.134;39663 B15168.102;45227 B15168.123;45358 B15168.103;33718 B15168.141;39665 B15168.106;45235 B15168.125;45381 B15168.107;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (443703) 67108864, degreeTerms% "13068 1;13071 -1;26032 -1;28712 -1;31751 -1;33666 -1;28757 -1;35226 -1;38968 -1;39621 -1;37022 -1;38614 -1;39919 -1;40469 -1;38646 -1;44091 -1;44351 -1;44485 -1;31734 -1;38999 -1;45110 -1;45186 -1;33715 -1;39663 -1;45227 -1;45358 -1;39899 -1;44373 -1;45783 -1;45835 -1;40493 -1;44502 -1;45875 -1;46077 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13071 B15168.137;26032 B15168.129;28712 B15168.84;31751 B15168.114;33666 B15168.85;28757 B15168.130;35226 B15168.86;38968 B15168.115;39621 B15168.87;37022 B15168.131;38614 B15168.92;39919 B15168.118;40469 B15168.93;38646 B15168.132;44091 B15168.94;44351 B15168.119;44485 B15168.95;31734 B15168.148;38999 B15168.100;45110 B15168.149;45186 B15168.101;33715 B15168.134;39663 B15168.102;45227 B15168.123;45358 B15168.103;39899 B15168.135;44373 B15168.108;45783 B15168.126;45835 B15168.109;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-41339) 16777216, degreeTerms% "13068 1;13070 -1;26053 -1;28731 -1;31761 -1;33687 -1;28771 -1;35234 -1;38978 -1;39642 -1;37022 -1;38614 -1;39919 -1;40469 -1;38646 -1;44091 -1;44351 -1;44485 -1;31737 -1;39001 -1;45117 -1;45208 -1;33718 -1;39665 -1;45235 -1;45381 -1;39899 -1;44373 -1;45783 -1;45835 -1;40493 -1;44502 -1;45875 -1;46077 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13070 B15168.137;26053 B15168.142;28731 B15168.88;31761 B15168.116;33687 B15168.89;28771 B15168.139;35234 B15168.90;38978 B15168.117;39642 B15168.91;37022 B15168.131;38614 B15168.92;39919 B15168.118;40469 B15168.93;38646 B15168.132;44091 B15168.94;44351 B15168.119;44485 B15168.95;31737 B15168.143;39001 B15168.104;45117 B15168.124;45208 B15168.105;33718 B15168.141;39665 B15168.106;45235 B15168.125;45381 B15168.107;39899 B15168.135;44373 B15168.108;45783 B15168.126;45835 B15168.109;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (4541) 524288, degreeTerms% "13068 1;13069 -1;23247 -1;31654 -1;43846 -1;44832 -1;23861 -1;32997 -1;44849 -1;44935 -1;31734 -1;38999 -1;45110 -1;45186 -1;33715 -1;39663 -1;45227 -1;45358 -1;31737 -1;39001 -1;45117 -1;45208 -1;33718 -1;39665 -1;45235 -1;45381 -1;39899 -1;44373 -1;45783 -1;45835 -1;40493 -1;44502 -1;45875 -1;46077 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13069 B15168.137;23247 B15168.144;31654 B15168.96;43846 B15168.145;44832 B15168.97;23861 B15168.140;32997 B15168.98;44849 B15168.121;44935 B15168.99;31734 B15168.148;38999 B15168.100;45110 B15168.149;45186 B15168.101;33715 B15168.134;39663 B15168.102;45227 B15168.123;45358 B15168.103;31737 B15168.143;39001 B15168.104;45117 B15168.124;45208 B15168.105;33718 B15168.141;39665 B15168.106;45235 B15168.125;45381 B15168.107;39899 B15168.135;44373 B15168.108;45783 B15168.126;45835 B15168.109;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1184839) 67108864, degreeTerms% "13075 1;13081 -1;22408 -1;23847 -1;25461 -1;32972 -1;28717 -1;33667 -1;35229 -1;39622 -1;28736 -1;33688 -1;35236 -1;39643 -1;38615 -1;40470 -1;44092 -1;44486 -1;31685 -1;44835 -1;32991 -1;44939 -1;38991 -1;45189 -1;39655 -1;45362 -1;38993 -1;45219 -1;39657 -1;45383 -1;44366 -1;45840 -1;44496 -1;46078 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13081 B15168.137;22408 B15168.80;23847 B15168.81;25461 B15168.82;32972 B15168.83;28717 B15168.84;33667 B15168.85;35229 B15168.86;39622 B15168.87;28736 B15168.88;33688 B15168.89;35236 B15168.152;39643 B15168.91;38615 B15168.92;40470 B15168.93;44092 B15168.94;44486 B15168.95;31685 B15168.96;44835 B15168.97;32991 B15168.98;44939 B15168.99;38991 B15168.100;45189 B15168.101;39655 B15168.102;45362 B15168.103;38993 B15168.104;45219 B15168.105;39657 B15168.106;45383 B15168.153;44366 B15168.108;45840 B15168.109;44496 B15168.110;46078 B15168.111"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1178489) 67108864, degreeTerms% "13075 1;13080 -1;23245 -1;23847 -1;31656 -1;32972 -1;31733 -1;33667 -1;38969 -1;39622 -1;31735 -1;33688 -1;38979 -1;39643 -1;39895 -1;40470 -1;44352 -1;44486 -1;43845 -1;44835 -1;44842 -1;44939 -1;45112 -1;45189 -1;45209 -1;45362 -1;45119 -1;45219 -1;45211 -1;45383 -1;45788 -1;45840 -1;45851 -1;46078 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13080 B15168.137;23245 B15168.112;23847 B15168.81;31656 B15168.113;32972 B15168.83;31733 B15168.114;33667 B15168.85;38969 B15168.115;39622 B15168.87;31735 B15168.116;33688 B15168.89;38979 B15168.117;39643 B15168.91;39895 B15168.118;40470 B15168.93;44352 B15168.119;44486 B15168.95;43845 B15168.120;44835 B15168.97;44842 B15168.121;44939 B15168.99;45112 B15168.149;45189 B15168.101;45209 B15168.123;45362 B15168.103;45119 B15168.154;45219 B15168.105;45211 B15168.125;45383 B15168.153;45788 B15168.126;45840 B15168.109;45851 B15168.127;46078 B15168.111"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (253555) 67108864, degreeTerms% "13075 1;13079 -1;22417 -1;25461 -1;31656 -1;32972 -1;28741 -1;35229 -1;38969 -1;39622 -1;28746 -1;35236 -1;38979 -1;39643 -1;38641 -1;44092 -1;44352 -1;44486 -1;23857 -1;32991 -1;44842 -1;44939 -1;33708 -1;39655 -1;45209 -1;45362 -1;33711 -1;39657 -1;45211 -1;45383 -1;40488 -1;44496 -1;45851 -1;46078 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13079 B15168.137;22417 B15168.138;25461 B15168.82;31656 B15168.113;32972 B15168.83;28741 B15168.130;35229 B15168.86;38969 B15168.115;39622 B15168.87;28746 B15168.139;35236 B15168.152;38979 B15168.117;39643 B15168.91;38641 B15168.132;44092 B15168.94;44352 B15168.119;44486 B15168.95;23857 B15168.140;32991 B15168.98;44842 B15168.121;44939 B15168.99;33708 B15168.134;39655 B15168.102;45209 B15168.123;45362 B15168.103;33711 B15168.141;39657 B15168.106;45211 B15168.125;45383 B15168.153;40488 B15168.136;44496 B15168.110;45851 B15168.127;46078 B15168.111"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-110199) 8388608, degreeTerms% "13075 1;13078 -1;26034 -1;28717 -1;31733 -1;33667 -1;28741 -1;35229 -1;38969 -1;39622 -1;37023 -1;38615 -1;39895 -1;40470 -1;38641 -1;44092 -1;44352 -1;44486 -1;31758 -1;38991 -1;45112 -1;45189 -1;33708 -1;39655 -1;45209 -1;45362 -1;39932 -1;44366 -1;45788 -1;45840 -1;40488 -1;44496 -1;45851 -1;46078 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13078 B15168.137;26034 B15168.129;28717 B15168.84;31733 B15168.114;33667 B15168.85;28741 B15168.130;35229 B15168.86;38969 B15168.115;39622 B15168.87;37023 B15168.131;38615 B15168.92;39895 B15168.118;40470 B15168.93;38641 B15168.132;44092 B15168.94;44352 B15168.119;44486 B15168.95;31758 B15168.148;38991 B15168.100;45112 B15168.149;45189 B15168.101;33708 B15168.134;39655 B15168.102;45209 B15168.123;45362 B15168.103;39932 B15168.135;44366 B15168.108;45788 B15168.126;45840 B15168.109;40488 B15168.136;44496 B15168.110;45851 B15168.127;46078 B15168.111"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-178667) 33554432, degreeTerms% "13075 1;13077 -1;26055 -1;28736 -1;31735 -1;33688 -1;28746 -1;35236 -1;38979 -1;39643 -1;37023 -1;38615 -1;39895 -1;40470 -1;38641 -1;44092 -1;44352 -1;44486 -1;31767 -1;38993 -1;45119 -1;45219 -1;33711 -1;39657 -1;45211 -1;45383 -1;39932 -1;44366 -1;45788 -1;45840 -1;40488 -1;44496 -1;45851 -1;46078 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13077 B15168.137;26055 B15168.155;28736 B15168.88;31735 B15168.116;33688 B15168.89;28746 B15168.139;35236 B15168.152;38979 B15168.117;39643 B15168.91;37023 B15168.131;38615 B15168.92;39895 B15168.118;40470 B15168.93;38641 B15168.132;44092 B15168.94;44352 B15168.119;44486 B15168.95;31767 B15168.143;38993 B15168.104;45119 B15168.154;45219 B15168.105;33711 B15168.141;39657 B15168.106;45211 B15168.125;45383 B15168.153;39932 B15168.135;44366 B15168.108;45788 B15168.126;45840 B15168.109;40488 B15168.136;44496 B15168.110;45851 B15168.127;46078 B15168.111"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-951779) 67108864, degreeTerms% "13075 1;13076 -1;23274 -1;31685 -1;43845 -1;44835 -1;23857 -1;32991 -1;44842 -1;44939 -1;31758 -1;38991 -1;45112 -1;45189 -1;33708 -1;39655 -1;45209 -1;45362 -1;31767 -1;38993 -1;45119 -1;45219 -1;33711 -1;39657 -1;45211 -1;45383 -1;39932 -1;44366 -1;45788 -1;45840 -1;40488 -1;44496 -1;45851 -1;46078 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13076 B15168.137;23274 B15168.144;31685 B15168.96;43845 B15168.120;44835 B15168.97;23857 B15168.140;32991 B15168.98;44842 B15168.121;44939 B15168.99;31758 B15168.148;38991 B15168.100;45112 B15168.149;45189 B15168.101;33708 B15168.134;39655 B15168.102;45209 B15168.123;45362 B15168.103;31767 B15168.143;38993 B15168.104;45119 B15168.154;45219 B15168.105;33711 B15168.141;39657 B15168.106;45211 B15168.125;45383 B15168.153;39932 B15168.135;44366 B15168.108;45788 B15168.126;45840 B15168.109;40488 B15168.136;44496 B15168.110;45851 B15168.127;46078 B15168.111"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-391021) 33554432, degreeTerms% "13082 1;13088 -1;22409 -1;23848 -1;25465 -1;32974 -1;28718 -1;33669 -1;35232 -1;39624 -1;28737 -1;33690 -1;35245 -1;39645 -1;38616 -1;40471 -1;44093 -1;44487 -1;31662 -1;44838 -1;33006 -1;44944 -1;39012 -1;45195 -1;39676 -1;45368 -1;39014 -1;45225 -1;39678 -1;45395 -1;44384 -1;45841 -1;44507 -1;46079 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13088 B15168.137;22409 B15168.80;23848 B15168.81;25465 B15168.82;32974 B15168.83;28718 B15168.84;33669 B15168.85;35232 B15168.86;39624 B15168.87;28737 B15168.88;33690 B15168.89;35245 B15168.90;39645 B15168.91;38616 B15168.92;40471 B15168.93;44093 B15168.94;44487 B15168.95;31662 B15168.96;44838 B15168.97;33006 B15168.98;44944 B15168.99;39012 B15168.100;45195 B15168.101;39676 B15168.102;45368 B15168.103;39014 B15168.104;45225 B15168.105;39678 B15168.106;45395 B15168.107;44384 B15168.108;45841 B15168.109;44507 B15168.110;46079 B15168.111"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-994751) 67108864, degreeTerms% "13082 1;13087 -1;23252 -1;23848 -1;31664 -1;32974 -1;31740 -1;33669 -1;38971 -1;39624 -1;31745 -1;33690 -1;38981 -1;39645 -1;39910 -1;40471 -1;44354 -1;44487 -1;43838 -1;44838 -1;44852 -1;44944 -1;45114 -1;45195 -1;45233 -1;45368 -1;45125 -1;45225 -1;45246 -1;45395 -1;45789 -1;45841 -1;45878 -1;46079 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13087 B15168.137;23252 B15168.112;23848 B15168.81;31664 B15168.113;32974 B15168.83;31740 B15168.146;33669 B15168.85;38971 B15168.115;39624 B15168.87;31745 B15168.147;33690 B15168.89;38981 B15168.117;39645 B15168.91;39910 B15168.118;40471 B15168.93;44354 B15168.119;44487 B15168.95;43838 B15168.120;44838 B15168.97;44852 B15168.121;44944 B15168.99;45114 B15168.156;45195 B15168.101;45233 B15168.123;45368 B15168.103;45125 B15168.150;45225 B15168.105;45246 B15168.125;45395 B15168.107;45789 B15168.126;45841 B15168.109;45878 B15168.127;46079 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-413047) 33554432, degreeTerms% "13082 1;13086 -1;22429 -1;25465 -1;31664 -1;32974 -1;28758 -1;35232 -1;38971 -1;39624 -1;28773 -1;35245 -1;38981 -1;39645 -1;38650 -1;44093 -1;44354 -1;44487 -1;23865 -1;33006 -1;44852 -1;44944 -1;33726 -1;39676 -1;45233 -1;45368 -1;33729 -1;39678 -1;45246 -1;45395 -1;40497 -1;44507 -1;45878 -1;46079 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13086 B15168.137;22429 B15168.138;25465 B15168.82;31664 B15168.113;32974 B15168.83;28758 B15168.130;35232 B15168.86;38971 B15168.115;39624 B15168.87;28773 B15168.139;35245 B15168.90;38981 B15168.117;39645 B15168.91;38650 B15168.132;44093 B15168.94;44354 B15168.119;44487 B15168.95;23865 B15168.140;33006 B15168.98;44852 B15168.121;44944 B15168.99;33726 B15168.134;39676 B15168.102;45233 B15168.123;45368 B15168.103;33729 B15168.141;39678 B15168.106;45246 B15168.125;45395 B15168.107;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-786415) 67108864, degreeTerms% "13082 1;13085 -1;26036 -1;28718 -1;31740 -1;33669 -1;28758 -1;35232 -1;38971 -1;39624 -1;37024 -1;38616 -1;39910 -1;40471 -1;38650 -1;44093 -1;44354 -1;44487 -1;31741 -1;39012 -1;45114 -1;45195 -1;33726 -1;39676 -1;45233 -1;45368 -1;39914 -1;44384 -1;45789 -1;45841 -1;40497 -1;44507 -1;45878 -1;46079 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13085 B15168.137;26036 B15168.129;28718 B15168.84;31740 B15168.146;33669 B15168.85;28758 B15168.130;35232 B15168.86;38971 B15168.115;39624 B15168.87;37024 B15168.131;38616 B15168.92;39910 B15168.118;40471 B15168.93;38650 B15168.132;44093 B15168.94;44354 B15168.119;44487 B15168.95;31741 B15168.148;39012 B15168.100;45114 B15168.156;45195 B15168.101;33726 B15168.134;39676 B15168.102;45233 B15168.123;45368 B15168.103;39914 B15168.135;44384 B15168.108;45789 B15168.126;45841 B15168.109;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-740827) 33554432, degreeTerms% "13082 1;13084 -1;26059 -1;28737 -1;31745 -1;33690 -1;28773 -1;35245 -1;38981 -1;39645 -1;37024 -1;38616 -1;39910 -1;40471 -1;38650 -1;44093 -1;44354 -1;44487 -1;31747 -1;39014 -1;45125 -1;45225 -1;33729 -1;39678 -1;45246 -1;45395 -1;39914 -1;44384 -1;45789 -1;45841 -1;40497 -1;44507 -1;45878 -1;46079 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13084 B15168.137;26059 B15168.142;28737 B15168.88;31745 B15168.147;33690 B15168.89;28773 B15168.139;35245 B15168.90;38981 B15168.117;39645 B15168.91;37024 B15168.131;38616 B15168.92;39910 B15168.118;40471 B15168.93;38650 B15168.132;44093 B15168.94;44354 B15168.119;44487 B15168.95;31747 B15168.151;39014 B15168.104;45125 B15168.150;45225 B15168.105;33729 B15168.141;39678 B15168.106;45246 B15168.125;45395 B15168.107;39914 B15168.135;44384 B15168.108;45789 B15168.126;45841 B15168.109;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-208991) 16777216, degreeTerms% "13082 1;13083 -1;23254 -1;31662 -1;43838 -1;44838 -1;23865 -1;33006 -1;44852 -1;44944 -1;31741 -1;39012 -1;45114 -1;45195 -1;33726 -1;39676 -1;45233 -1;45368 -1;31747 -1;39014 -1;45125 -1;45225 -1;33729 -1;39678 -1;45246 -1;45395 -1;39914 -1;44384 -1;45789 -1;45841 -1;40497 -1;44507 -1;45878 -1;46079 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13083 B15168.137;23254 B15168.144;31662 B15168.96;43838 B15168.120;44838 B15168.97;23865 B15168.140;33006 B15168.98;44852 B15168.121;44944 B15168.99;31741 B15168.148;39012 B15168.100;45114 B15168.156;45195 B15168.101;33726 B15168.134;39676 B15168.102;45233 B15168.123;45368 B15168.103;31747 B15168.151;39014 B15168.104;45125 B15168.150;45225 B15168.105;33729 B15168.141;39678 B15168.106;45246 B15168.125;45395 B15168.107;39914 B15168.135;44384 B15168.108;45789 B15168.126;45841 B15168.109;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-39359) 8388608, degreeTerms% "13089 1;13093 -1;22410 -1;23849 -1;25462 -1;32975 -2;28714 -1;33670 -1;35228 -1;39625 -2;28738 -1;33694 -1;35241 -1;39648 -2;38618 -1;40473 -1;44094 -1;44489 -2;31683 -1;44834 -1;44937 -1;38972 -1;45188 -1;45360 -1;38984 -1;45220 -1;45390 -1;44356 -1;45842 -1;46080 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13093 B15168.79;22410 B15168.80;23849 B15168.81;25462 B15168.82;32975 B15168.83;28714 B15168.84;33670 B15168.85;35228 B15168.86;39625 B15168.87;28738 B15168.88;33694 B15168.89;35241 B15168.90;39648 B15168.91;38618 B15168.92;40473 B15168.93;44094 B15168.94;44489 B15168.95;31683 B15168.96;44834 B15168.97;32975 B15168.98;44937 B15168.99;38972 B15168.100;45188 B15168.101;39625 B15168.102;45360 B15168.103;38984 B15168.104;45220 B15168.105;39648 B15168.106;45390 B15168.107;44356 B15168.108;45842 B15168.109;44489 B15168.110;46080 B15168.111"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-439611) 67108864, degreeTerms% "13089 1;13090 -1;23270 -1;23849 -1;31683 -1;32975 -1;31749 -1;33670 -1;38972 -1;39625 -1;31764 -1;33694 -1;38984 -1;39648 -1;39921 -1;40473 -1;44356 -1;44489 -1;43859 -1;44834 -2;44937 -1;45109 -1;45188 -2;45360 -1;45123 -1;45220 -2;45390 -1;45790 -1;45842 -2;46080 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13090 B15168.79;23270 B15168.112;23849 B15168.81;31683 B15168.113;32975 B15168.83;31749 B15168.146;33670 B15168.85;38972 B15168.115;39625 B15168.87;31764 B15168.116;33694 B15168.89;38984 B15168.117;39648 B15168.91;39921 B15168.118;40473 B15168.93;44356 B15168.119;44489 B15168.95;43859 B15168.120;44834 B15168.97;44834 B15168.121;44937 B15168.99;45109 B15168.156;45188 B15168.101;45188 B15168.123;45360 B15168.103;45123 B15168.124;45220 B15168.105;45220 B15168.125;45390 B15168.107;45790 B15168.126;45842 B15168.109;45842 B15168.127;46080 B15168.111"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15344
end
