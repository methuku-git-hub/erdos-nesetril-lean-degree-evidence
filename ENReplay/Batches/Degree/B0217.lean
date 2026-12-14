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
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P022
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P066
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1284911) 67108864, degreeTerms% "11894 1;11895 -1;35667 -1;35859 -1;36067 -2;36577 -2;36616 -1;36755 -1;40560 -1;42888 -1;42979 -2;43251 -2;43292 -1;43479 -1;40583 -1;42893 -1;42989 -2;43258 -2;43301 -1;43485 -1;43375 -1;43524 -1;43563 -2;43598 -2;43609 -1;43633 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11895 B13824.64;35667 B13824.65;35859 B13824.53;36067 B13824.9;36577 B13824.10;36067 B13824.61;36577 B13824.54;36616 B13824.11;36755 B13824.12;40560 B13824.38;42888 B13824.72;42979 B13824.13;43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B13824.16;40583 B13824.66;42893 B13824.57;42989 B13824.25;43258 B13824.26;42989 B13824.63;43258 B13824.58;43301 B13824.27;43485 B13824.28;43375 B13824.46;43524 B13824.59;43563 B13824.67;43598 B13824.30;43563 B13824.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-789409) 33554432, degreeTerms% "11899 1;11903 -1;20930 -1;21472 -2;21549 -1;35855 -2;36567 -2;36576 -2;36751 -2;42890 -1;43252 -2;43480 -1;35860 -1;36578 -2;36756 -1;42891 -2;43253 -2;43257 -2;43481 -2;43525 -1;43599 -2;43634 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11903 B13824.50;20930 B13824.51;21472 B13824.2;21472 B13824.85;21549 B13824.4;35855 B13824.35;36567 B13824.6;36576 B13824.37;36751 B13824.8;35855 B13824.86;36576 B13824.10;36567 B13824.54;36751 B13824.87;42890 B13824.39;43252 B13824.14;43252 B13824.88;43480 B13824.16;35860 B13824.55;36578 B13824.18;36578 B13824.89;36756 B13824.20;42891 B13824.43;43253 B13824.22;43257 B13824.45;43481 B13824.24;42891 B13824.90;43257 B13824.26;43253 B13824.58;43481 B13824.91;43525 B13824.59;43599 B13824.30;43599 B13824.92;43634 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-990513) 33554432, degreeTerms% "11899 1;11902 -1;21054 -1;21472 -1;21488 -1;21549 -1;36050 -1;36567 -1;36603 -2;36751 -2;36066 -1;36576 -1;42980 -1;43252 -1;43293 -1;43480 -1;36068 -1;36578 -1;36617 -1;36756 -1;42981 -1;43253 -1;43294 -2;43481 -2;42988 -1;43257 -1;43564 -1;43599 -1;43610 -1;43634 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11902 B13824.93;21054 B13824.1;21472 B13824.2;21488 B13824.3;21549 B13824.4;36050 B13824.5;36567 B13824.6;36603 B13824.7;36751 B13824.8;36066 B13824.9;36576 B13824.10;36603 B13824.94;36751 B13824.87;42980 B13824.13;43252 B13824.14;43293 B13824.15;43480 B13824.16;36068 B13824.17;36578 B13824.18;36617 B13824.19;36756 B13824.20;42981 B13824.21;43253 B13824.22;43294 B13824.23;43481 B13824.24;42988 B13824.25;43257 B13824.26;43294 B13824.95;43481 B13824.91;43564 B13824.67;43599 B13824.30;43610 B13824.68;43634 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-990513) 33554432, degreeTerms% "11899 1;11902 -1;21054 -1;21472 -1;21488 -1;21549 -1;36066 -1;36576 -1;36603 -2;36751 -2;36050 -1;36567 -1;42980 -1;43252 -1;43293 -1;43480 -1;36068 -1;36578 -1;36617 -1;36756 -1;42988 -1;43257 -1;43294 -2;43481 -2;42981 -1;43253 -1;43564 -1;43599 -1;43610 -1;43634 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11902 B13824.93;21054 B13824.1;21472 B13824.2;21488 B13824.3;21549 B13824.4;36050 B13824.5;36567 B13824.6;36603 B13824.7;36751 B13824.8;36066 B13824.9;36576 B13824.10;36603 B13824.94;36751 B13824.87;42980 B13824.13;43252 B13824.14;43293 B13824.15;43480 B13824.16;36068 B13824.17;36578 B13824.18;36617 B13824.19;36756 B13824.20;42981 B13824.21;43253 B13824.22;43294 B13824.23;43481 B13824.24;42988 B13824.25;43257 B13824.26;43294 B13824.95;43481 B13824.91;43564 B13824.67;43599 B13824.30;43610 B13824.68;43634 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-130701) 8388608, degreeTerms% "11899 1;11901 -1;35663 -1;35855 -1;36050 -1;36567 -1;36066 -1;36576 -1;36603 -1;36751 -1;40563 -1;42890 -1;42980 -2;43252 -2;43293 -1;43480 -1;40569 -1;42891 -1;42981 -1;43253 -1;42988 -1;43257 -1;43294 -1;43481 -1;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11901 B13824.93;35663 B13824.34;35855 B13824.35;36050 B13824.5;36567 B13824.6;36066 B13824.36;36576 B13824.37;36603 B13824.7;36751 B13824.8;40563 B13824.38;42890 B13824.39;42980 B13824.13;43252 B13824.14;42980 B13824.96;43252 B13824.88;43293 B13824.15;43480 B13824.16;40569 B13824.42;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-130701) 8388608, degreeTerms% "11899 1;11901 -1;35663 -1;35855 -1;36066 -1;36576 -1;36050 -1;36567 -1;36603 -1;36751 -1;40563 -1;42890 -1;42980 -2;43252 -2;43293 -1;43480 -1;40569 -1;42891 -1;42988 -1;43257 -1;42981 -1;43253 -1;43294 -1;43481 -1;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11901 B13824.93;35663 B13824.34;35855 B13824.35;36050 B13824.5;36567 B13824.6;36066 B13824.36;36576 B13824.37;36603 B13824.7;36751 B13824.8;40563 B13824.38;42890 B13824.39;42980 B13824.13;43252 B13824.14;42980 B13824.96;43252 B13824.88;43293 B13824.15;43480 B13824.16;40569 B13824.42;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-379023) 16777216, degreeTerms% "11899 1;11900 -1;35668 -1;35860 -1;36068 -2;36578 -2;36617 -1;36756 -1;40569 -2;42891 -2;42981 -2;43253 -2;42988 -2;43257 -2;43294 -2;43481 -2;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11900 B13824.50;35668 B13824.76;35860 B13824.55;36068 B13824.17;36578 B13824.18;36068 B13824.98;36578 B13824.89;36617 B13824.19;36756 B13824.20;40569 B13824.42;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;40569 B13824.99;42891 B13824.90;42988 B13824.25;43257 B13824.26;42981 B13824.63;43253 B13824.58;43294 B13824.95;43481 B13824.91;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2550267) 67108864, degreeTerms% "11904 1;11907 -1;21068 -1;21497 -1;21502 -1;21550 -1;36094 -3;36629 -3;36637 -3;36759 -3;43018 -3;43314 -3;43322 -3;43489 -3;43571 -1;43613 -1;43617 -1;43635 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11907 B13824.100;21068 B13824.101;21497 B13824.102;21502 B13824.103;21550 B13824.104;36094 B13824.105;36629 B13824.106;36637 B13824.107;36759 B13824.108;36094 B13824.109;36629 B13824.110;36637 B13824.111;36759 B13824.112;43018 B13824.113;43314 B13824.114;43322 B13824.115;43489 B13824.116;36094 B13824.117;36629 B13824.118;36637 B13824.119;36759 B13824.120;43018 B13824.121;43314 B13824.122;43322 B13824.123;43489 B13824.124;43018 B13824.125;43314 B13824.126;43322 B13824.127;43489 B13824.128;43571 B13824.129;43613 B13824.130;43617 B13824.131;43635 B13824.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2550267) 67108864, degreeTerms% "11904 1;11907 -1;21068 -1;21497 -1;21502 -1;21550 -1;36094 -3;36629 -3;36637 -3;36759 -3;43018 -3;43314 -3;43322 -3;43489 -3;43571 -1;43613 -1;43617 -1;43635 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-631059) 16777216, degreeTerms% "11904 1;11906 -1;21084 -1;21502 -2;21550 -1;36125 -3;36637 -6;36759 -3;43050 -3;43322 -6;43489 -3;43591 -1;43617 -2;43635 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11906 B13824.133;21084 B13824.134;21502 B13824.103;21502 B13824.135;21550 B13824.104;36125 B13824.136;36637 B13824.107;36637 B13824.137;36759 B13824.108;36125 B13824.138;36637 B13824.111;36637 B13824.139;36759 B13824.112;43050 B13824.140;43322 B13824.115;43322 B13824.141;43489 B13824.116;36125 B13824.142;36637 B13824.119;36637 B13824.143;36759 B13824.120;43050 B13824.144;43322 B13824.123;43322 B13824.145;43489 B13824.124;43050 B13824.146;43322 B13824.127;43322 B13824.147;43489 B13824.128;43591 B13824.148;43617 B13824.131;43617 B13824.149;43635 B13824.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11905 B13824.150;35863 B13824.151;36094 B13824.105;36094 B13824.152;36629 B13824.106;36125 B13824.136;36637 B13824.107;36637 B13824.137;36759 B13824.108;42895 B13824.153;43018 B13824.113;43018 B13824.154;43314 B13824.114;43050 B13824.140;43322 B13824.115;43322 B13824.141;43489 B13824.116;42895 B13824.155;43018 B13824.121;43018 B13824.156;43314 B13824.122;43050 B13824.144;43322 B13824.123;43322 B13824.145;43489 B13824.124;43526 B13824.157;43571 B13824.129;43571 B13824.158;43613 B13824.130;43591 B13824.148;43617 B13824.131;43617 B13824.149;43635 B13824.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-160509) 33554432, degreeTerms% "11908 1;11911 -1;21069 -1;21498 -2;21551 -1;36095 -3;36630 -6;36760 -3;43019 -3;43315 -6;43490 -3;43572 -1;43614 -2;43636 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11911 B13824.133;21069 B13824.101;21498 B13824.102;21498 B13824.103;21551 B13824.104;36095 B13824.105;36630 B13824.106;36630 B13824.107;36760 B13824.108;36095 B13824.109;36630 B13824.110;36630 B13824.111;36760 B13824.112;43019 B13824.113;43315 B13824.114;43315 B13824.115;43490 B13824.116;36095 B13824.117;36630 B13824.118;36630 B13824.119;36760 B13824.120;43019 B13824.121;43315 B13824.122;43315 B13824.123;43490 B13824.124;43019 B13824.125;43315 B13824.126;43315 B13824.127;43490 B13824.128;43572 B13824.129;43614 B13824.130;43614 B13824.131;43636 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-958687) 67108864, degreeTerms% "11908 1;11910 -1;21072 -1;21498 -1;21505 -1;21551 -1;36099 -3;36630 -3;36641 -3;36760 -3;43023 -3;43315 -3;43326 -3;43490 -3;43575 -1;43614 -1;43620 -1;43636 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11910 B13824.159;21072 B13824.160;21498 B13824.102;21505 B13824.135;21551 B13824.104;36099 B13824.152;36630 B13824.106;36641 B13824.137;36760 B13824.108;36099 B13824.161;36630 B13824.110;36641 B13824.139;36760 B13824.112;43023 B13824.154;43315 B13824.114;43326 B13824.141;43490 B13824.116;36099 B13824.162;36630 B13824.118;36641 B13824.143;36760 B13824.120;43023 B13824.156;43315 B13824.122;43326 B13824.145;43490 B13824.124;43023 B13824.163;43315 B13824.126;43326 B13824.147;43490 B13824.128;43575 B13824.158;43614 B13824.130;43620 B13824.149;43636 B13824.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-958687) 67108864, degreeTerms% "11908 1;11910 -1;21072 -1;21498 -1;21505 -1;21551 -1;36099 -3;36630 -3;36641 -3;36760 -3;43023 -3;43315 -3;43326 -3;43490 -3;43575 -1;43614 -1;43620 -1;43636 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11909 B13824.150;35864 B13824.151;36095 B13824.105;36099 B13824.152;36630 B13824.106;36099 B13824.136;36630 B13824.107;36641 B13824.137;36760 B13824.108;42896 B13824.153;43019 B13824.113;43023 B13824.154;43315 B13824.114;43023 B13824.140;43315 B13824.115;43326 B13824.141;43490 B13824.116;42896 B13824.155;43019 B13824.121;43023 B13824.156;43315 B13824.122;43023 B13824.144;43315 B13824.123;43326 B13824.145;43490 B13824.124;43527 B13824.157;43572 B13824.129;43575 B13824.158;43614 B13824.130;43575 B13824.148;43614 B13824.131;43620 B13824.149;43636 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-343825) 67108864, degreeTerms% "11912 1;11917 -1;21070 -1;21499 -1;21503 -1;21552 -1;36096 -1;36631 -1;36638 -1;36761 -1;36098 -2;36633 -2;36640 -2;36762 -2;43021 -2;43317 -2;43324 -2;43492 -2;43022 -1;43318 -1;43325 -1;43493 -1;43574 -1;43615 -1;43619 -1;43637 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11917 B13824.133;21070 B13824.101;21499 B13824.102;21503 B13824.103;21552 B13824.104;36096 B13824.105;36631 B13824.106;36638 B13824.107;36761 B13824.108;36098 B13824.109;36633 B13824.110;36640 B13824.111;36762 B13824.112;43021 B13824.113;43317 B13824.114;43324 B13824.115;43492 B13824.116;36098 B13824.117;36633 B13824.118;36640 B13824.119;36762 B13824.120;43021 B13824.121;43317 B13824.122;43324 B13824.123;43492 B13824.124;43022 B13824.125;43318 B13824.126;43325 B13824.127;43493 B13824.128;43574 B13824.129;43615 B13824.130;43619 B13824.131;43637 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-441451) 33554432, degreeTerms% "11912 1;11916 -1;21073 -1;21499 -1;21508 -1;21552 -1;36100 -1;36631 -1;36645 -1;36761 -1;36101 -2;36633 -2;36646 -2;36762 -2;43024 -2;43317 -2;43330 -2;43492 -2;43025 -1;43318 -1;43331 -1;43493 -1;43576 -1;43615 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11916 B13824.133;21073 B13824.160;21499 B13824.102;21508 B13824.135;21552 B13824.104;36100 B13824.152;36631 B13824.106;36645 B13824.137;36761 B13824.108;36101 B13824.161;36633 B13824.110;36646 B13824.139;36762 B13824.112;43024 B13824.154;43317 B13824.114;43330 B13824.141;43492 B13824.116;36101 B13824.162;36633 B13824.118;36646 B13824.143;36762 B13824.120;43024 B13824.156;43317 B13824.122;43330 B13824.145;43492 B13824.124;43025 B13824.163;43318 B13824.126;43331 B13824.147;43493 B13824.128;43576 B13824.158;43615 B13824.130;43623 B13824.149;43637 B13824.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1176177) 67108864, degreeTerms% "11912 1;11915 -1;21085 -1;21503 -1;21508 -1;21552 -1;36126 -1;36638 -1;36645 -1;36761 -1;36127 -2;36640 -2;36646 -2;36762 -2;43051 -2;43324 -2;43330 -2;43492 -2;43052 -1;43325 -1;43331 -1;43493 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11915 B13824.133;21085 B13824.134;21503 B13824.103;21508 B13824.135;21552 B13824.104;36126 B13824.136;36638 B13824.107;36645 B13824.137;36761 B13824.108;36127 B13824.138;36640 B13824.111;36646 B13824.139;36762 B13824.112;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B13824.116;36127 B13824.142;36640 B13824.119;36646 B13824.143;36762 B13824.120;43051 B13824.144;43324 B13824.123;43330 B13824.145;43492 B13824.124;43052 B13824.146;43325 B13824.127;43331 B13824.147;43493 B13824.128;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-21537) 67108864, degreeTerms% "11912 1;11914 -1;35865 -1;36096 -1;36100 -1;36631 -1;36126 -1;36638 -1;36645 -1;36761 -1;42897 -2;43021 -2;43024 -2;43317 -2;43051 -2;43324 -2;43330 -2;43492 -2;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11914 B13824.133;35865 B13824.151;36096 B13824.105;36100 B13824.152;36631 B13824.106;36126 B13824.136;36638 B13824.107;36645 B13824.137;36761 B13824.108;42897 B13824.153;43021 B13824.113;43024 B13824.154;43317 B13824.114;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B13824.116;42897 B13824.155;43021 B13824.121;43024 B13824.156;43317 B13824.122;43051 B13824.144;43324 B13824.123;43330 B13824.145;43492 B13824.124;43528 B13824.157;43574 B13824.129;43576 B13824.158;43615 B13824.130;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-262961) 33554432, degreeTerms% "11912 1;11913 -1;35866 -1;36098 -1;36101 -1;36633 -1;36127 -1;36640 -1;36646 -1;36762 -1;42897 -1;43021 -1;43024 -1;43317 -1;43051 -1;43324 -1;43330 -1;43492 -1;42898 -1;43022 -1;43025 -1;43318 -1;43052 -1;43325 -1;43331 -1;43493 -1;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11913 B13824.164;35866 B13824.165;36098 B13824.109;36101 B13824.161;36633 B13824.110;36127 B13824.138;36640 B13824.111;36646 B13824.139;36762 B13824.112;42897 B13824.153;43021 B13824.113;43024 B13824.154;43317 B13824.114;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B13824.116;42898 B13824.166;43022 B13824.125;43025 B13824.163;43318 B13824.126;43052 B13824.146;43325 B13824.127;43331 B13824.147;43493 B13824.128;43528 B13824.157;43574 B13824.129;43576 B13824.158;43615 B13824.130;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-262961) 33554432, degreeTerms% "11912 1;11913 -1;35866 -1;36098 -1;36101 -1;36633 -1;36127 -1;36640 -1;36646 -1;36762 -1;42897 -1;43021 -1;43024 -1;43317 -1;43051 -1;43324 -1;43330 -1;43492 -1;42898 -1;43022 -1;43025 -1;43318 -1;43052 -1;43325 -1;43331 -1;43493 -1;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-304169) 33554432, degreeTerms% "11918 1;11922 -1;21074 -1;21501 -1;21506 -1;21553 -1;36102 -1;36634 -1;36642 -1;36763 -1;36103 -2;36635 -2;36644 -2;36764 -2;43026 -2;43319 -2;43328 -2;43495 -2;43027 -1;43320 -1;43329 -1;43496 -1;43577 -1;43616 -1;43622 -1;43639 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11922 B13824.100;21074 B13824.101;21501 B13824.102;21506 B13824.103;21553 B13824.104;36102 B13824.105;36634 B13824.106;36642 B13824.107;36763 B13824.108;36103 B13824.109;36635 B13824.110;36644 B13824.111;36764 B13824.112;43026 B13824.113;43319 B13824.114;43328 B13824.115;43495 B13824.116;36103 B13824.117;36635 B13824.118;36644 B13824.119;36764 B13824.120;43026 B13824.121;43319 B13824.122;43328 B13824.123;43495 B13824.124;43027 B13824.125;43320 B13824.126;43329 B13824.127;43496 B13824.128;43577 B13824.129;43616 B13824.130;43622 B13824.131;43639 B13824.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-304169) 33554432, degreeTerms% "11918 1;11922 -1;21074 -1;21501 -1;21506 -1;21553 -1;36102 -1;36634 -1;36642 -1;36763 -1;36103 -2;36635 -2;36644 -2;36764 -2;43026 -2;43319 -2;43328 -2;43495 -2;43027 -1;43320 -1;43329 -1;43496 -1;43577 -1;43616 -1;43622 -1;43639 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-873921) 67108864, degreeTerms% "11918 1;11921 -1;21078 -1;21506 -2;21553 -1;36108 -1;36642 -2;36763 -1;36120 -2;36644 -4;36764 -2;43039 -2;43328 -4;43495 -2;43046 -1;43329 -2;43496 -1;43586 -1;43622 -2;43639 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11921 B13824.133;21078 B13824.134;21506 B13824.103;21506 B13824.135;21553 B13824.104;36108 B13824.136;36642 B13824.107;36642 B13824.137;36763 B13824.108;36120 B13824.138;36644 B13824.111;36644 B13824.139;36764 B13824.112;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B13824.116;36120 B13824.142;36644 B13824.119;36644 B13824.143;36764 B13824.120;43039 B13824.144;43328 B13824.123;43328 B13824.145;43495 B13824.124;43046 B13824.146;43329 B13824.127;43329 B13824.147;43496 B13824.128;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-411763) 67108864, degreeTerms% "11918 1;11920 -1;35867 -1;36102 -2;36634 -1;36108 -1;36642 -2;36763 -1;42899 -2;43026 -4;43319 -2;43039 -2;43328 -4;43495 -2;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11920 B13824.133;35867 B13824.151;36102 B13824.105;36102 B13824.152;36634 B13824.106;36108 B13824.136;36642 B13824.107;36642 B13824.137;36763 B13824.108;42899 B13824.153;43026 B13824.113;43026 B13824.154;43319 B13824.114;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B13824.116;42899 B13824.155;43026 B13824.121;43026 B13824.156;43319 B13824.122;43039 B13824.144;43328 B13824.123;43328 B13824.145;43495 B13824.124;43529 B13824.157;43577 B13824.129;43577 B13824.158;43616 B13824.130;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1324581) 67108864, degreeTerms% "11918 1;11919 -1;35868 -1;36103 -2;36635 -1;36120 -1;36644 -2;36764 -1;42899 -1;43026 -2;43319 -1;43039 -1;43328 -2;43495 -1;42900 -1;43027 -2;43320 -1;43046 -1;43329 -2;43496 -1;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11919 B13824.164;35868 B13824.165;36103 B13824.109;36103 B13824.161;36635 B13824.110;36120 B13824.138;36644 B13824.111;36644 B13824.139;36764 B13824.112;42899 B13824.153;43026 B13824.113;43026 B13824.154;43319 B13824.114;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B13824.116;42900 B13824.166;43027 B13824.125;43027 B13824.163;43320 B13824.126;43046 B13824.146;43329 B13824.127;43329 B13824.147;43496 B13824.128;43529 B13824.157;43577 B13824.129;43577 B13824.158;43616 B13824.130;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1324581) 67108864, degreeTerms% "11918 1;11919 -1;35868 -1;36103 -2;36635 -1;36120 -1;36644 -2;36764 -1;42899 -1;43026 -2;43319 -1;43039 -1;43328 -2;43495 -1;42900 -1;43027 -2;43320 -1;43046 -1;43329 -2;43496 -1;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1530961) 33554432, degreeTerms% "11923 1;11927 -1;21075 -1;21509 -2;21554 -1;36105 -1;36648 -2;36766 -1;36118 -2;36664 -4;36773 -2;43036 -2;43342 -4;43505 -2;43045 -1;43353 -2;43513 -1;43584 -1;43625 -2;43640 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11927 B13824.133;21075 B13824.101;21509 B13824.102;21509 B13824.103;21554 B13824.104;36105 B13824.105;36648 B13824.106;36648 B13824.107;36766 B13824.108;36118 B13824.109;36664 B13824.110;36664 B13824.111;36773 B13824.112;43036 B13824.113;43342 B13824.114;43342 B13824.115;43505 B13824.116;36118 B13824.117;36664 B13824.118;36664 B13824.119;36773 B13824.120;43036 B13824.121;43342 B13824.122;43342 B13824.123;43505 B13824.124;43045 B13824.125;43353 B13824.126;43353 B13824.127;43513 B13824.128;43584 B13824.129;43625 B13824.130;43625 B13824.131;43640 B13824.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows13904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1969811) 67108864, degreeTerms% "11923 1;11926 -1;21086 -1;21509 -1;21520 -1;21554 -1;36129 -1;36648 -1;36672 -1;36766 -1;36134 -2;36664 -2;36675 -2;36773 -2;43054 -2;43342 -2;43358 -2;43505 -2;43062 -1;43353 -1;43363 -1;43513 -1;43594 -1;43625 -1;43631 -1;43640 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11926 B13824.159;21086 B13824.160;21509 B13824.102;21520 B13824.135;21554 B13824.104;36129 B13824.152;36648 B13824.106;36672 B13824.137;36766 B13824.108;36134 B13824.161;36664 B13824.110;36675 B13824.139;36773 B13824.112;43054 B13824.154;43342 B13824.114;43358 B13824.141;43505 B13824.116;36134 B13824.162;36664 B13824.118;36675 B13824.143;36773 B13824.120;43054 B13824.156;43342 B13824.122;43358 B13824.145;43505 B13824.124;43062 B13824.163;43353 B13824.126;43363 B13824.147;43513 B13824.128;43594 B13824.158;43625 B13824.130;43631 B13824.149;43640 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1969811) 67108864, degreeTerms% "11923 1;11926 -1;21086 -1;21509 -1;21520 -1;21554 -1;36129 -1;36648 -1;36672 -1;36766 -1;36134 -2;36664 -2;36675 -2;36773 -2;43054 -2;43342 -2;43358 -2;43505 -2;43062 -1;43353 -1;43363 -1;43513 -1;43594 -1;43625 -1;43631 -1;43640 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1610319) 33554432, degreeTerms% "11923 1;11925 -1;35870 -1;36105 -1;36129 -2;36648 -2;36672 -1;36766 -1;42902 -2;43036 -2;43054 -4;43342 -4;43358 -2;43505 -2;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11925 B13824.133;35870 B13824.151;36105 B13824.105;36129 B13824.152;36648 B13824.106;36129 B13824.136;36648 B13824.107;36672 B13824.137;36766 B13824.108;42902 B13824.153;43036 B13824.113;43054 B13824.154;43342 B13824.114;43054 B13824.140;43342 B13824.115;43358 B13824.141;43505 B13824.116;42902 B13824.155;43036 B13824.121;43054 B13824.156;43342 B13824.122;43054 B13824.144;43342 B13824.123;43358 B13824.145;43505 B13824.124;43531 B13824.157;43584 B13824.129;43594 B13824.158;43625 B13824.130;43594 B13824.148;43625 B13824.131;43631 B13824.149;43640 B13824.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-367685) 16777216, degreeTerms% "11923 1;11924 -1;35875 -1;36118 -1;36134 -2;36664 -2;36675 -1;36773 -1;42902 -1;43036 -1;43054 -2;43342 -2;43358 -1;43505 -1;42910 -1;43045 -1;43062 -2;43353 -2;43363 -1;43513 -1;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11924 B13824.164;35875 B13824.165;36118 B13824.109;36134 B13824.161;36664 B13824.110;36134 B13824.138;36664 B13824.111;36675 B13824.139;36773 B13824.112;42902 B13824.153;43036 B13824.113;43054 B13824.154;43342 B13824.114;43054 B13824.140;43342 B13824.115;43358 B13824.141;43505 B13824.116;42910 B13824.166;43045 B13824.125;43062 B13824.163;43353 B13824.126;43062 B13824.146;43353 B13824.127;43363 B13824.147;43513 B13824.128;43531 B13824.157;43584 B13824.129;43594 B13824.158;43625 B13824.130;43594 B13824.148;43625 B13824.131;43631 B13824.149;43640 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-367685) 16777216, degreeTerms% "11923 1;11924 -1;35875 -1;36118 -1;36134 -2;36664 -2;36675 -1;36773 -1;42902 -1;43036 -1;43054 -2;43342 -2;43358 -1;43505 -1;42910 -1;43045 -1;43062 -2;43353 -2;43363 -1;43513 -1;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-210433) 8388608, degreeTerms% "11928 1;11932 -1;21076 -1;21510 -2;21555 -1;36107 -2;36650 -4;36768 -2;43037 -1;43343 -2;43506 -1;36119 -1;36665 -2;36774 -1;43038 -2;43344 -4;43507 -2;43585 -1;43626 -2;43641 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11932 B13824.133;21076 B13824.101;21510 B13824.102;21510 B13824.103;21555 B13824.104;36107 B13824.105;36650 B13824.106;36650 B13824.107;36768 B13824.108;36107 B13824.109;36650 B13824.110;36650 B13824.111;36768 B13824.112;43037 B13824.113;43343 B13824.114;43343 B13824.115;43506 B13824.116;36119 B13824.117;36665 B13824.118;36665 B13824.119;36774 B13824.120;43038 B13824.121;43344 B13824.122;43344 B13824.123;43507 B13824.124;43038 B13824.125;43344 B13824.126;43344 B13824.127;43507 B13824.128;43585 B13824.129;43626 B13824.130;43626 B13824.131;43641 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2163689) 67108864, degreeTerms% "11928 1;11931 -1;21087 -1;21510 -1;21521 -1;21555 -1;36130 -2;36650 -2;36673 -2;36768 -2;43055 -1;43343 -1;43359 -1;43506 -1;36135 -1;36665 -1;36676 -1;36774 -1;43056 -2;43344 -2;43360 -2;43507 -2;43595 -1;43626 -1;43632 -1;43641 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11931 B13824.159;21087 B13824.160;21510 B13824.102;21521 B13824.135;21555 B13824.104;36130 B13824.152;36650 B13824.106;36673 B13824.137;36768 B13824.108;36130 B13824.161;36650 B13824.110;36673 B13824.139;36768 B13824.112;43055 B13824.154;43343 B13824.114;43359 B13824.141;43506 B13824.116;36135 B13824.162;36665 B13824.118;36676 B13824.143;36774 B13824.120;43056 B13824.156;43344 B13824.122;43360 B13824.145;43507 B13824.124;43056 B13824.163;43344 B13824.126;43360 B13824.147;43507 B13824.128;43595 B13824.158;43626 B13824.130;43632 B13824.149;43641 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2163689) 67108864, degreeTerms% "11928 1;11931 -1;21087 -1;21510 -1;21521 -1;21555 -1;36130 -2;36650 -2;36673 -2;36768 -2;43055 -1;43343 -1;43359 -1;43506 -1;36135 -1;36665 -1;36676 -1;36774 -1;43056 -2;43344 -2;43360 -2;43507 -2;43595 -1;43626 -1;43632 -1;43641 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-297117) 33554432, degreeTerms% "11928 1;11930 -1;35871 -1;36107 -1;36130 -2;36650 -2;36673 -1;36768 -1;42903 -1;43037 -1;43055 -2;43343 -2;43359 -1;43506 -1;42904 -1;43038 -1;43056 -2;43344 -2;43360 -1;43507 -1;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11930 B13824.167;35871 B13824.151;36107 B13824.105;36130 B13824.152;36650 B13824.106;36130 B13824.136;36650 B13824.107;36673 B13824.137;36768 B13824.108;42903 B13824.153;43037 B13824.113;43055 B13824.154;43343 B13824.114;43055 B13824.140;43343 B13824.115;43359 B13824.141;43506 B13824.116;42904 B13824.155;43038 B13824.121;43056 B13824.156;43344 B13824.122;43056 B13824.144;43344 B13824.123;43360 B13824.145;43507 B13824.124;43532 B13824.157;43585 B13824.129;43595 B13824.158;43626 B13824.130;43595 B13824.148;43626 B13824.131;43632 B13824.149;43641 B13824.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-297117) 33554432, degreeTerms% "11928 1;11930 -1;35871 -1;36107 -1;36130 -2;36650 -2;36673 -1;36768 -1;42903 -1;43037 -1;43055 -2;43343 -2;43359 -1;43506 -1;42904 -1;43038 -1;43056 -2;43344 -2;43360 -1;43507 -1;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3278507) 67108864, degreeTerms% "11928 1;11929 -1;35876 -1;36119 -1;36135 -2;36665 -2;36676 -1;36774 -1;42904 -2;43038 -2;43056 -4;43344 -4;43360 -2;43507 -2;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11929 B13824.133;35876 B13824.168;36119 B13824.117;36135 B13824.162;36665 B13824.118;36135 B13824.142;36665 B13824.119;36676 B13824.143;36774 B13824.120;42904 B13824.155;43038 B13824.121;43056 B13824.156;43344 B13824.122;43056 B13824.144;43344 B13824.123;43360 B13824.145;43507 B13824.124;42904 B13824.166;43038 B13824.125;43056 B13824.163;43344 B13824.126;43056 B13824.146;43344 B13824.127;43360 B13824.147;43507 B13824.128;43532 B13824.157;43585 B13824.129;43595 B13824.158;43626 B13824.130;43595 B13824.148;43626 B13824.131;43632 B13824.149;43641 B13824.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (66025) 16777216, degreeTerms% "11933 1;11937 -1;21079 -1;21512 -1;21515 -1;21556 -1;36109 -1;36651 -1;36654 -1;36769 -1;36122 -2;36666 -2;36669 -2;36775 -2;43040 -2;43345 -2;43348 -2;43508 -2;43048 -1;43354 -1;43356 -1;43514 -1;43587 -1;43627 -1;43629 -1;43642 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11937 B13824.100;21079 B13824.101;21512 B13824.102;21515 B13824.103;21556 B13824.104;36109 B13824.105;36651 B13824.106;36654 B13824.107;36769 B13824.108;36122 B13824.109;36666 B13824.110;36669 B13824.111;36775 B13824.112;43040 B13824.113;43345 B13824.114;43348 B13824.115;43508 B13824.116;36122 B13824.117;36666 B13824.118;36669 B13824.119;36775 B13824.120;43040 B13824.121;43345 B13824.122;43348 B13824.123;43508 B13824.124;43048 B13824.125;43354 B13824.126;43356 B13824.127;43514 B13824.128;43587 B13824.129;43627 B13824.130;43629 B13824.131;43642 B13824.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (66025) 16777216, degreeTerms% "11933 1;11937 -1;21079 -1;21512 -1;21515 -1;21556 -1;36109 -1;36651 -1;36654 -1;36769 -1;36122 -2;36666 -2;36669 -2;36775 -2;43040 -2;43345 -2;43348 -2;43508 -2;43048 -1;43354 -1;43356 -1;43514 -1;43587 -1;43627 -1;43629 -1;43642 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-458359) 16777216, degreeTerms% "11933 1;11936 -1;21088 -1;21515 -2;21556 -1;36131 -1;36654 -2;36769 -1;36136 -2;36669 -4;36775 -2;43057 -2;43348 -4;43508 -2;43063 -1;43356 -2;43514 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11936 B13824.133;21088 B13824.134;21515 B13824.103;21515 B13824.135;21556 B13824.104;36131 B13824.136;36654 B13824.107;36654 B13824.137;36769 B13824.108;36136 B13824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;36136 B13824.142;36669 B13824.119;36669 B13824.143;36775 B13824.120;43057 B13824.144;43348 B13824.123;43348 B13824.145;43508 B13824.124;43063 B13824.146;43356 B13824.127;43356 B13824.147;43514 B13824.128;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (3097) 16777216, degreeTerms% "11933 1;11935 -1;35872 -1;36109 -2;36651 -1;36131 -1;36654 -2;36769 -1;42905 -2;43040 -4;43345 -2;43057 -2;43348 -4;43508 -2;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11935 B13824.133;35872 B13824.151;36109 B13824.105;36109 B13824.152;36651 B13824.106;36131 B13824.136;36654 B13824.107;36654 B13824.137;36769 B13824.108;42905 B13824.153;43040 B13824.113;43040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;42905 B13824.155;43040 B13824.121;43040 B13824.156;43345 B13824.122;43057 B13824.144;43348 B13824.123;43348 B13824.145;43508 B13824.124;43533 B13824.157;43587 B13824.129;43587 B13824.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (227383) 67108864, degreeTerms% "11933 1;11934 -1;35877 -1;36122 -2;36666 -1;36136 -1;36669 -2;36775 -1;42905 -1;43040 -2;43345 -1;43057 -1;43348 -2;43508 -1;42911 -1;43048 -2;43354 -1;43063 -1;43356 -2;43514 -1;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11934 B13824.164;35877 B13824.165;36122 B13824.109;36122 B13824.161;36666 B13824.110;36136 B13824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;42905 B13824.153;43040 B13824.113;43040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;42911 B13824.166;43048 B13824.125;43048 B13824.163;43354 B13824.126;43063 B13824.146;43356 B13824.127;43356 B13824.147;43514 B13824.128;43533 B13824.157;43587 B13824.129;43587 B13824.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (227383) 67108864, degreeTerms% "11933 1;11934 -1;35877 -1;36122 -2;36666 -1;36136 -1;36669 -2;36775 -1;42905 -1;43040 -2;43345 -1;43057 -1;43348 -2;43508 -1;42911 -1;43048 -2;43354 -1;43063 -1;43356 -2;43514 -1;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11934 B13824.164;35877 B13824.165;36122 B13824.109;36122 B13824.161;36666 B13824.110;36136 B13824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;42905 B13824.153;43040 B13824.113;43040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;42911 B13824.166;43048 B13824.125;43048 B13824.163;43354 B13824.126;43063 B13824.146;43356 B13824.127;43356 B13824.147;43514 B13824.128;43533 B13824.157;43587 B13824.129;43587 B13824.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-516249) 33554432, degreeTerms% "11938 1;11942 -1;21080 -1;21513 -1;21516 -1;21557 -1;36110 -1;36653 -2;36655 -1;36771 -2;36121 -1;36668 -1;43041 -1;43346 -1;43349 -1;43509 -1;36123 -1;36667 -1;36670 -1;36776 -1;43042 -1;43347 -2;43350 -1;43510 -2;43047 -1;43355 -1;43588 -1;43628 -1;43630 -1;43643 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11942 B13824.169;21080 B13824.101;21513 B13824.102;21516 B13824.103;21557 B13824.104;36110 B13824.105;36653 B13824.106;36655 B13824.107;36771 B13824.108;36121 B13824.109;36653 B13824.170;36668 B13824.111;36771 B13824.171;43041 B13824.113;43346 B13824.114;43349 B13824.115;43509 B13824.116;36123 B13824.117;36667 B13824.118;36670 B13824.119;36776 B13824.120;43042 B13824.121;43347 B13824.122;43350 B13824.123;43510 B13824.124;43047 B13824.125;43347 B13824.172;43355 B13824.127;43510 B13824.173;43588 B13824.129;43628 B13824.130;43630 B13824.131;43643 B13824.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-516249) 33554432, degreeTerms% "11938 1;11942 -1;21080 -1;21513 -1;21516 -1;21557 -1;36121 -1;36653 -2;36668 -1;36771 -2;36110 -1;36655 -1;43041 -1;43346 -1;43349 -1;43509 -1;36123 -1;36667 -1;36670 -1;36776 -1;43047 -1;43347 -2;43355 -1;43510 -2;43042 -1;43350 -1;43588 -1;43628 -1;43630 -1;43643 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11942 B13824.169;21080 B13824.101;21513 B13824.102;21516 B13824.103;21557 B13824.104;36110 B13824.105;36653 B13824.106;36655 B13824.107;36771 B13824.108;36121 B13824.109;36653 B13824.170;36668 B13824.111;36771 B13824.171;43041 B13824.113;43346 B13824.114;43349 B13824.115;43509 B13824.116;36123 B13824.117;36667 B13824.118;36670 B13824.119;36776 B13824.120;43042 B13824.121;43347 B13824.122;43350 B13824.123;43510 B13824.124;43047 B13824.125;43347 B13824.172;43355 B13824.127;43510 B13824.173;43588 B13824.129;43628 B13824.130;43630 B13824.131;43643 B13824.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-968553) 67108864, degreeTerms% "11938 1;11941 -1;21089 -1;21516 -2;21557 -1;36132 -2;36655 -2;36668 -2;36771 -2;43058 -1;43349 -2;43509 -1;36137 -1;36670 -2;36776 -1;43059 -2;43350 -2;43355 -2;43510 -2;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11941 B13824.133;21089 B13824.134;21516 B13824.103;21516 B13824.174;21557 B13824.104;36132 B13824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;36132 B13824.175;36668 B13824.111;36655 B13824.139;36771 B13824.171;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B13824.116;36137 B13824.142;36670 B13824.119;36670 B13824.177;36776 B13824.120;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;43059 B13824.178;43355 B13824.127;43350 B13824.147;43510 B13824.173;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1272187) 67108864, degreeTerms% "11938 1;11940 -1;35873 -1;36110 -1;36121 -1;36653 -1;36132 -1;36655 -1;36668 -1;36771 -1;42906 -1;43041 -2;43346 -1;43058 -1;43349 -2;43509 -1;42907 -1;43042 -1;43047 -1;43347 -1;43059 -1;43350 -1;43355 -1;43510 -1;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11940 B13824.169;35873 B13824.151;36110 B13824.105;36121 B13824.152;36653 B13824.106;36132 B13824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;42906 B13824.153;43041 B13824.113;43041 B13824.180;43346 B13824.114;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B13824.116;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;43534 B13824.157;43588 B13824.129;43588 B13824.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1272187) 67108864, degreeTerms% "11938 1;11940 -1;35873 -1;36121 -1;36110 -1;36653 -1;36132 -1;36668 -1;36655 -1;36771 -1;42906 -1;43041 -2;43346 -1;43058 -1;43349 -2;43509 -1;42907 -1;43047 -1;43042 -1;43347 -1;43059 -1;43355 -1;43350 -1;43510 -1;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11940 B13824.169;35873 B13824.151;36110 B13824.105;36121 B13824.152;36653 B13824.106;36132 B13824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;42906 B13824.153;43041 B13824.113;43041 B13824.180;43346 B13824.114;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B13824.116;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;43534 B13824.157;43588 B13824.129;43588 B13824.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-555755) 33554432, degreeTerms% "11938 1;11939 -1;35878 -1;36123 -2;36667 -1;36137 -1;36670 -2;36776 -1;42907 -2;43042 -2;43047 -2;43347 -2;43059 -2;43350 -2;43355 -2;43510 -2;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11939 B13824.133;35878 B13824.168;36123 B13824.117;36123 B13824.182;36667 B13824.118;36137 B13824.142;36670 B13824.119;36670 B13824.177;36776 B13824.120;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;42907 B13824.183;43047 B13824.125;43042 B13824.163;43347 B13824.172;43059 B13824.178;43355 B13824.127;43350 B13824.147;43510 B13824.173;43534 B13824.157;43588 B13824.129;43588 B13824.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3238773) 67108864, degreeTerms% "02362 1;02363 -1;11947 -1;12448 -1;13106 -3;13289 -3;13934 -3;14210 -3;14375 -1;14467 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02363 B13824.184;11947 B13824.185;12448 B13824.186;13106 B13824.187;13289 B13824.188;13106 B13824.189;13289 B13824.190;13934 B13824.191;14210 B13824.192;13106 B13824.193;13289 B13824.194;13934 B13824.195;14210 B13824.196;13934 B13824.197;14210 B13824.198;14375 B13824.199;14467 B13824.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (37523) 67108864, degreeTerms% "02362 1;02369 -1;04671 -1;12448 -1;06942 -3;13289 -3;09440 -3;14210 -3;12263 -1;14467 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02369 B13824.184;04671 B13824.201;06942 B13824.202;06942 B13824.203;09440 B13824.204;06942 B13824.205;09440 B13824.206;09440 B13824.207;12263 B13824.208;12448 B13824.186;13289 B13824.188;13289 B13824.190;14210 B13824.192;13289 B13824.194;14210 B13824.196;14210 B13824.198;14467 B13824.200"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12263 -1;14467 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02365 B13824.209;05949 B13824.210;06942 B13824.202;09003 B13824.211;09440 B13824.204;09003 B13824.212;09440 B13824.206;12182 B13824.213;12263 B13824.208;13106 B13824.187;13289 B13824.188;13934 B13824.191;14210 B13824.192;13934 B13824.195;14210 B13824.196;14375 B13824.199;14467 B13824.200"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12263 -1;14467 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def row11 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12263 -1;14467 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3449813) 67108864, degreeTerms% "11943 1;11947 -1;21558 -1;23217 -1;23241 -3;30891 -3;30975 -3;37873 -3;38010 -1;43658 -1;43736 -1;43818 -1;43840 -3;43897 -3;43948 -3;44009 -3;44071 -1;44135 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11947 B13824.214;21558 B13824.215;23217 B13824.216;23241 B13824.217;30891 B13824.218;23241 B13824.219;30891 B13824.220;30975 B13824.221;37873 B13824.222;23241 B13824.223;30891 B13824.224;30975 B13824.225;37873 B13824.226;30975 B13824.227;37873 B13824.228;38010 B13824.229;43658 B13824.230;43736 B13824.231;43818 B13824.232;43840 B13824.233;43897 B13824.234;43840 B13824.235;43897 B13824.236;43948 B13824.237;44009 B13824.238;43840 B13824.239;43897 B13824.240;43948 B13824.241;44009 B13824.242;43948 B13824.243;44009 B13824.244;44071 B13824.245;44135 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-19185) 33554432, degreeTerms% "11943 1;11946 -1;21667 -1;23217 -1;25094 -3;30891 -3;34758 -3;37873 -3;43644 -1;43658 -1;23580 -1;43818 -1;32444 -3;43897 -3;38637 -3;44009 -3;44098 -1;44135 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11946 B13824.214;21667 B13824.247;23217 B13824.216;25094 B13824.248;30891 B13824.218;25094 B13824.249;30891 B13824.220;34758 B13824.250;37873 B13824.222;25094 B13824.251;30891 B13824.224;34758 B13824.252;37873 B13824.226;34758 B13824.253;37873 B13824.228;43644 B13824.254;43658 B13824.230;23580 B13824.255;43818 B13824.232;32444 B13824.256;43897 B13824.234;32444 B13824.257;43897 B13824.236;38637 B13824.258;44009 B13824.238;32444 B13824.259;43897 B13824.240;38637 B13824.260;44009 B13824.242;38637 B13824.261;44009 B13824.244;44098 B13824.262;44135 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11945 B13824.263;21978 B13824.264;23241 B13824.217;25094 B13824.248;30891 B13824.218;28129 B13824.265;30975 B13824.221;34758 B13824.250;37873 B13824.222;28129 B13824.266;30975 B13824.225;34758 B13824.252;37873 B13824.226;37852 B13824.267;38010 B13824.229;43644 B13824.254;43658 B13824.230;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B13824.238;38371 B13824.270;43948 B13824.241;38637 B13824.260;44009 B13824.242;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13936
end
