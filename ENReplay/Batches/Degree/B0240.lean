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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15360
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P060
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951
public import ENReplay.Keys.P041
public import ENReplay.Keys.P045
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P062
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-39359) 8388608, degreeTerms% "13089 1;13093 -1;22410 -1;25462 -1;31683 -1;32975 -2;28714 -1;35228 -1;38972 -1;39625 -2;28738 -1;35241 -1;38984 -1;39648 -2;38618 -1;44094 -1;44356 -1;44489 -2;23849 -1;44834 -1;44937 -1;33670 -1;45188 -1;45360 -1;33694 -1;45220 -1;45390 -1;40473 -1;45842 -1;46080 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13093 B15360.0;22410 B15360.1;23849 B15360.2;25462 B15360.3;32975 B15360.4;28714 B15360.5;33670 B15360.6;35228 B15360.7;39625 B15360.8;28738 B15360.9;33694 B15360.10;35241 B15360.11;39648 B15360.12;38618 B15360.13;40473 B15360.14;44094 B15360.15;44489 B15360.16;31683 B15360.17;44834 B15360.18;32975 B15360.19;44937 B15360.20;38972 B15360.21;45188 B15360.22;39625 B15360.23;45360 B15360.24;38984 B15360.25;45220 B15360.26;39648 B15360.27;45390 B15360.28;44356 B15360.29;45842 B15360.30;44489 B15360.31;46080 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (43087) 67108864, degreeTerms% "13089 1;13092 -1;26028 -1;28714 -2;31749 -2;33670 -2;35228 -1;38972 -2;39625 -2;37016 -1;38618 -2;39921 -2;40473 -2;44094 -1;44356 -2;44489 -2;45109 -1;45188 -2;45360 -1;45790 -1;45842 -2;46080 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13092 B15360.33;26028 B15360.34;28714 B15360.5;31749 B15360.35;33670 B15360.6;28714 B15360.36;35228 B15360.7;38972 B15360.37;39625 B15360.8;37016 B15360.38;38618 B15360.13;39921 B15360.39;40473 B15360.14;38618 B15360.40;44094 B15360.15;44356 B15360.41;44489 B15360.16;31749 B15360.42;38972 B15360.21;45109 B15360.43;45188 B15360.22;33670 B15360.44;39625 B15360.23;45188 B15360.45;45360 B15360.24;39921 B15360.46;44356 B15360.29;45790 B15360.47;45842 B15360.30;40473 B15360.48;44489 B15360.31;45842 B15360.49;46080 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-537465) 67108864, degreeTerms% "13089 1;13091 -1;26058 -1;28738 -2;31764 -2;33694 -2;35241 -1;38984 -2;39648 -2;37016 -1;38618 -2;39921 -2;40473 -2;44094 -1;44356 -2;44489 -2;45123 -1;45220 -2;45390 -1;45790 -1;45842 -2;46080 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13091 B15360.33;26058 B15360.50;28738 B15360.9;31764 B15360.51;33694 B15360.10;28738 B15360.52;35241 B15360.11;38984 B15360.53;39648 B15360.12;37016 B15360.38;38618 B15360.13;39921 B15360.39;40473 B15360.14;38618 B15360.40;44094 B15360.15;44356 B15360.41;44489 B15360.16;31764 B15360.54;38984 B15360.25;45123 B15360.55;45220 B15360.26;33694 B15360.56;39648 B15360.27;45220 B15360.57;45390 B15360.28;39921 B15360.46;44356 B15360.29;45790 B15360.47;45842 B15360.30;40473 B15360.48;44489 B15360.31;45842 B15360.49;46080 B15360.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-439611) 67108864, degreeTerms% "13089 1;13090 -1;23270 -1;31683 -1;43859 -1;44834 -2;23849 -1;32975 -1;44937 -1;31749 -1;38972 -1;45109 -1;45188 -2;33670 -1;39625 -1;45360 -1;31764 -1;38984 -1;45123 -1;45220 -2;33694 -1;39648 -1;45390 -1;39921 -1;44356 -1;45790 -1;45842 -2;40473 -1;44489 -1;46080 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13090 B15360.0;23270 B15360.58;23849 B15360.2;31683 B15360.59;32975 B15360.4;31749 B15360.35;33670 B15360.6;38972 B15360.37;39625 B15360.8;31764 B15360.51;33694 B15360.10;38984 B15360.53;39648 B15360.12;39921 B15360.39;40473 B15360.14;44356 B15360.41;44489 B15360.16;43859 B15360.60;44834 B15360.18;44834 B15360.61;44937 B15360.20;45109 B15360.43;45188 B15360.22;45188 B15360.45;45360 B15360.24;45123 B15360.55;45220 B15360.26;45220 B15360.57;45390 B15360.28;45790 B15360.47;45842 B15360.30;45842 B15360.49;46080 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-651833) 33554432, degreeTerms% "13094 1;13097 -1;22411 -1;23850 -1;25463 -1;32976 -2;28719 -1;33673 -1;35230 -2;39627 -2;28733 -1;33691 -1;39646 -2;38620 -1;40474 -1;44095 -1;44490 -2;31684 -1;44836 -1;44940 -1;38982 -1;45190 -1;45363 -2;38974 -1;45218 -1;44357 -1;45843 -1;46081 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13097 B15360.62;22411 B15360.1;23850 B15360.2;25463 B15360.3;32976 B15360.4;28719 B15360.5;33673 B15360.6;35230 B15360.7;39627 B15360.8;28733 B15360.9;33691 B15360.10;35230 B15360.63;39646 B15360.12;38620 B15360.13;40474 B15360.14;44095 B15360.15;44490 B15360.16;31684 B15360.17;44836 B15360.18;32976 B15360.64;44940 B15360.20;38982 B15360.21;45190 B15360.22;39646 B15360.23;45363 B15360.24;38974 B15360.25;45218 B15360.26;39627 B15360.27;45363 B15360.65;44357 B15360.66;45843 B15360.30;44490 B15360.67;46081 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-890089) 33554432, degreeTerms% "13094 1;13095 -1;23271 -1;23850 -1;31684 -1;32976 -1;31752 -1;33673 -1;38974 -1;39627 -1;31757 -1;33691 -1;38982 -1;39646 -1;39923 -1;40474 -1;44357 -1;44490 -1;43860 -1;44836 -2;44940 -1;45113 -2;45190 -2;45218 -2;45363 -2;45791 -1;45843 -2;46081 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13095 B15360.62;23271 B15360.58;23850 B15360.2;31684 B15360.68;32976 B15360.4;31752 B15360.69;33673 B15360.6;38974 B15360.37;39627 B15360.8;31757 B15360.70;33691 B15360.10;38982 B15360.53;39646 B15360.12;39923 B15360.39;40474 B15360.14;44357 B15360.41;44490 B15360.16;43860 B15360.60;44836 B15360.18;44836 B15360.71;44940 B15360.20;45113 B15360.72;45190 B15360.22;45218 B15360.45;45363 B15360.24;45113 B15360.73;45218 B15360.26;45190 B15360.57;45363 B15360.65;45791 B15360.47;45843 B15360.30;45843 B15360.74;46081 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-651833) 33554432, degreeTerms% "13094 1;13097 -1;22411 -1;25463 -1;31684 -1;32976 -2;28733 -1;35230 -2;38974 -1;39627 -2;28719 -1;38982 -1;39646 -2;38620 -1;44095 -1;44357 -1;44490 -2;23850 -1;44836 -1;44940 -1;33691 -1;45218 -1;45363 -2;33673 -1;45190 -1;40474 -1;45843 -1;46081 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13097 B15360.62;22411 B15360.1;23850 B15360.2;25463 B15360.3;32976 B15360.4;28719 B15360.5;33673 B15360.6;35230 B15360.7;39627 B15360.8;28733 B15360.9;33691 B15360.10;35230 B15360.63;39646 B15360.12;38620 B15360.13;40474 B15360.14;44095 B15360.15;44490 B15360.16;31684 B15360.17;44836 B15360.18;32976 B15360.64;44940 B15360.20;38982 B15360.21;45190 B15360.22;39646 B15360.23;45363 B15360.24;38974 B15360.25;45218 B15360.26;39627 B15360.27;45363 B15360.65;44357 B15360.66;45843 B15360.30;44490 B15360.67;46081 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-913889) 67108864, degreeTerms% "13094 1;13096 -1;26035 -1;28719 -1;31752 -1;33673 -1;28733 -1;35230 -1;38974 -1;39627 -1;37019 -1;38620 -2;39923 -2;40474 -2;44095 -1;44357 -2;44490 -2;31757 -1;38982 -1;45113 -1;45190 -1;33691 -1;39646 -1;45218 -1;45363 -1;45791 -1;45843 -2;46081 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13096 B15360.62;26035 B15360.34;28719 B15360.5;31752 B15360.69;33673 B15360.6;28733 B15360.36;35230 B15360.7;38974 B15360.37;39627 B15360.8;37019 B15360.38;38620 B15360.13;39923 B15360.39;40474 B15360.14;38620 B15360.75;44095 B15360.15;44357 B15360.41;44490 B15360.16;31757 B15360.42;38982 B15360.21;45113 B15360.72;45190 B15360.22;33691 B15360.44;39646 B15360.23;45218 B15360.45;45363 B15360.24;39923 B15360.76;44357 B15360.66;45791 B15360.47;45843 B15360.30;40474 B15360.77;44490 B15360.67;45843 B15360.74;46081 B15360.32"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-913889) 67108864, degreeTerms% "13094 1;13096 -1;26035 -1;28733 -1;31757 -1;33691 -1;28719 -1;35230 -1;38982 -1;39646 -1;37019 -1;38620 -2;39923 -2;40474 -2;44095 -1;44357 -2;44490 -2;31752 -1;38974 -1;45113 -1;45218 -1;33673 -1;39627 -1;45190 -1;45363 -1;45791 -1;45843 -2;46081 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13096 B15360.62;26035 B15360.34;28719 B15360.5;31752 B15360.69;33673 B15360.6;28733 B15360.36;35230 B15360.7;38974 B15360.37;39627 B15360.8;37019 B15360.38;38620 B15360.13;39923 B15360.39;40474 B15360.14;38620 B15360.75;44095 B15360.15;44357 B15360.41;44490 B15360.16;31757 B15360.42;38982 B15360.21;45113 B15360.72;45190 B15360.22;33691 B15360.44;39646 B15360.23;45218 B15360.45;45363 B15360.24;39923 B15360.76;44357 B15360.66;45791 B15360.47;45843 B15360.30;40474 B15360.77;44490 B15360.67;45843 B15360.74;46081 B15360.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-890089) 33554432, degreeTerms% "13094 1;13095 -1;23271 -1;31684 -1;43860 -1;44836 -2;23850 -1;32976 -1;44940 -1;31757 -1;38982 -1;45113 -2;45190 -2;33691 -1;39646 -1;45218 -2;45363 -2;31752 -1;38974 -1;33673 -1;39627 -1;39923 -1;44357 -1;45791 -1;45843 -2;40474 -1;44490 -1;46081 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13095 B15360.62;23271 B15360.58;23850 B15360.2;31684 B15360.68;32976 B15360.4;31752 B15360.69;33673 B15360.6;38974 B15360.37;39627 B15360.8;31757 B15360.70;33691 B15360.10;38982 B15360.53;39646 B15360.12;39923 B15360.39;40474 B15360.14;44357 B15360.41;44490 B15360.16;43860 B15360.60;44836 B15360.18;44836 B15360.71;44940 B15360.20;45113 B15360.72;45190 B15360.22;45218 B15360.45;45363 B15360.24;45113 B15360.73;45218 B15360.26;45190 B15360.57;45363 B15360.65;45791 B15360.47;45843 B15360.30;45843 B15360.74;46081 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-611061) 67108864, degreeTerms% "13098 1;13104 -1;22412 -1;23851 -1;25466 -1;32978 -1;28715 -1;33671 -1;35231 -1;39629 -1;28734 -1;33692 -1;35243 -1;39650 -1;38617 -1;40472 -1;44096 -1;44491 -1;31686 -1;44837 -1;33012 -1;44941 -1;39021 -1;45192 -1;39685 -1;45365 -1;39028 -1;45222 -1;39692 -1;45392 -1;44395 -1;45844 -1;44516 -1;46082 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13104 B15360.33;22412 B15360.1;23851 B15360.2;25466 B15360.3;32978 B15360.4;28715 B15360.5;33671 B15360.6;35231 B15360.7;39629 B15360.8;28734 B15360.9;33692 B15360.10;35243 B15360.11;39650 B15360.12;38617 B15360.13;40472 B15360.14;44096 B15360.15;44491 B15360.16;31686 B15360.17;44837 B15360.18;33012 B15360.19;44941 B15360.20;39021 B15360.21;45192 B15360.22;39685 B15360.23;45365 B15360.24;39028 B15360.25;45222 B15360.26;39692 B15360.27;45392 B15360.28;44395 B15360.29;45844 B15360.30;44516 B15360.31;46082 B15360.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1110909) 67108864, degreeTerms% "13098 1;13103 -1;23272 -1;23851 -1;31694 -1;32978 -1;31750 -1;33671 -1;38976 -1;39629 -1;31762 -1;33692 -1;38986 -1;39650 -1;39920 -1;40472 -1;44360 -1;44491 -1;43861 -1;44837 -1;44851 -1;44941 -1;45111 -1;45192 -1;45230 -1;45365 -1;45123 -1;45222 -1;45243 -1;45392 -1;45792 -1;45844 -1;45882 -1;46082 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13103 B15360.33;23272 B15360.58;23851 B15360.2;31694 B15360.59;32978 B15360.4;31750 B15360.35;33671 B15360.6;38976 B15360.37;39629 B15360.8;31762 B15360.51;33692 B15360.10;38986 B15360.53;39650 B15360.12;39920 B15360.39;40472 B15360.14;44360 B15360.41;44491 B15360.16;43861 B15360.60;44837 B15360.18;44851 B15360.61;44941 B15360.20;45111 B15360.43;45192 B15360.22;45230 B15360.45;45365 B15360.24;45123 B15360.78;45222 B15360.26;45243 B15360.57;45392 B15360.28;45792 B15360.47;45844 B15360.30;45882 B15360.49;46082 B15360.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-31413) 8388608, degreeTerms% "13098 1;13102 -1;22433 -1;25466 -1;31694 -1;32978 -1;28755 -1;35231 -1;38976 -1;39629 -1;28764 -1;35243 -1;38986 -1;39650 -1;38653 -1;44096 -1;44360 -1;44491 -1;23869 -1;33012 -1;44851 -1;44941 -1;33731 -1;39685 -1;45230 -1;45365 -1;33736 -1;39692 -1;45243 -1;45392 -1;40499 -1;44516 -1;45882 -1;46082 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13102 B15360.33;22433 B15360.79;25466 B15360.3;31694 B15360.59;32978 B15360.4;28755 B15360.36;35231 B15360.7;38976 B15360.37;39629 B15360.8;28764 B15360.52;35243 B15360.11;38986 B15360.53;39650 B15360.12;38653 B15360.40;44096 B15360.15;44360 B15360.41;44491 B15360.16;23869 B15360.80;33012 B15360.19;44851 B15360.61;44941 B15360.20;33731 B15360.44;39685 B15360.23;45230 B15360.45;45365 B15360.24;33736 B15360.56;39692 B15360.27;45243 B15360.57;45392 B15360.28;40499 B15360.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-44757) 67108864, degreeTerms% "13098 1;13101 -1;26029 -1;28715 -1;31750 -1;33671 -1;28755 -1;35231 -1;38976 -1;39629 -1;37010 -1;38617 -1;39920 -1;40472 -1;38653 -1;44096 -1;44360 -1;44491 -1;31754 -1;39021 -1;45111 -1;45192 -1;33731 -1;39685 -1;45230 -1;45365 -1;39935 -1;44395 -1;45792 -1;45844 -1;40499 -1;44516 -1;45882 -1;46082 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13101 B15360.33;26029 B15360.34;28715 B15360.5;31750 B15360.35;33671 B15360.6;28755 B15360.36;35231 B15360.7;38976 B15360.37;39629 B15360.8;37010 B15360.38;38617 B15360.13;39920 B15360.39;40472 B15360.14;38653 B15360.40;44096 B15360.15;44360 B15360.41;44491 B15360.16;31754 B15360.42;39021 B15360.21;45111 B15360.43;45192 B15360.22;33731 B15360.44;39685 B15360.23;45230 B15360.45;45365 B15360.24;39935 B15360.46;44395 B15360.29;45792 B15360.47;45844 B15360.30;40499 B15360.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-660669) 67108864, degreeTerms% "13098 1;13100 -1;26041 -1;28734 -1;31762 -1;33692 -1;28764 -1;35243 -1;38986 -1;39650 -1;37010 -1;38617 -1;39920 -1;40472 -1;38653 -1;44096 -1;44360 -1;44491 -1;31764 -1;39028 -1;45123 -1;45222 -1;33736 -1;39692 -1;45243 -1;45392 -1;39935 -1;44395 -1;45792 -1;45844 -1;40499 -1;44516 -1;45882 -1;46082 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13100 B15360.33;26041 B15360.50;28734 B15360.9;31762 B15360.51;33692 B15360.10;28764 B15360.52;35243 B15360.11;38986 B15360.53;39650 B15360.12;37010 B15360.38;38617 B15360.13;39920 B15360.39;40472 B15360.14;38653 B15360.40;44096 B15360.15;44360 B15360.41;44491 B15360.16;31764 B15360.81;39028 B15360.25;45123 B15360.78;45222 B15360.26;33736 B15360.56;39692 B15360.27;45243 B15360.57;45392 B15360.28;39935 B15360.46;44395 B15360.29;45792 B15360.47;45844 B15360.30;40499 B15360.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1469977) 67108864, degreeTerms% "13098 1;13099 -1;23278 -1;31686 -1;43861 -1;44837 -1;23869 -1;33012 -1;44851 -1;44941 -1;31754 -1;39021 -1;45111 -1;45192 -1;33731 -1;39685 -1;45230 -1;45365 -1;31764 -1;39028 -1;45123 -1;45222 -1;33736 -1;39692 -1;45243 -1;45392 -1;39935 -1;44395 -1;45792 -1;45844 -1;40499 -1;44516 -1;45882 -1;46082 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13099 B15360.33;23278 B15360.82;31686 B15360.17;43861 B15360.60;44837 B15360.18;23869 B15360.80;33012 B15360.19;44851 B15360.61;44941 B15360.20;31754 B15360.42;39021 B15360.21;45111 B15360.43;45192 B15360.22;33731 B15360.44;39685 B15360.23;45230 B15360.45;45365 B15360.24;31764 B15360.81;39028 B15360.25;45123 B15360.78;45222 B15360.26;33736 B15360.56;39692 B15360.27;45243 B15360.57;45392 B15360.28;39935 B15360.46;44395 B15360.29;45792 B15360.47;45844 B15360.30;40499 B15360.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1995199) 67108864, degreeTerms% "13105 1;13110 -1;22413 -1;23852 -1;25467 -1;32987 -1;28739 -2;33704 -2;35233 -2;39651 -2;38637 -1;40484 -1;44098 -1;44492 -1;31650 -1;44840 -1;32994 -1;44953 -1;38996 -2;45207 -2;39660 -2;45380 -2;44369 -1;45845 -1;44498 -1;46083 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13110 B15360.33;22413 B15360.1;23852 B15360.2;25467 B15360.3;32987 B15360.4;28739 B15360.5;33704 B15360.6;35233 B15360.7;39651 B15360.8;28739 B15360.9;33704 B15360.10;35233 B15360.11;39651 B15360.12;38637 B15360.13;40484 B15360.14;44098 B15360.15;44492 B15360.16;31650 B15360.17;44840 B15360.18;32994 B15360.19;44953 B15360.20;38996 B15360.21;45207 B15360.22;39660 B15360.23;45380 B15360.24;38996 B15360.25;45207 B15360.26;39660 B15360.27;45380 B15360.28;44369 B15360.29;45845 B15360.30;44498 B15360.31;46083 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-360241) 16777216, degreeTerms% "13105 1;13109 -1;23273 -1;23852 -1;31695 -1;32987 -1;31765 -2;33704 -2;38987 -2;39651 -2;39930 -1;40484 -1;44361 -1;44492 -1;43840 -1;44840 -1;44854 -1;44953 -1;45116 -2;45207 -2;45234 -2;45380 -2;45793 -1;45845 -1;45873 -1;46083 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13109 B15360.33;23273 B15360.58;23852 B15360.2;31695 B15360.59;32987 B15360.4;31765 B15360.69;33704 B15360.6;38987 B15360.37;39651 B15360.8;31765 B15360.51;33704 B15360.10;38987 B15360.53;39651 B15360.12;39930 B15360.39;40484 B15360.14;44361 B15360.41;44492 B15360.16;43840 B15360.83;44840 B15360.18;44854 B15360.61;44953 B15360.20;45116 B15360.84;45207 B15360.22;45234 B15360.45;45380 B15360.24;45116 B15360.55;45207 B15360.26;45234 B15360.57;45380 B15360.28;45793 B15360.47;45845 B15360.30;45873 B15360.49;46083 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-358693) 8388608, degreeTerms% "13105 1;13108 -1;22424 -1;25467 -1;31695 -1;32987 -1;28769 -2;35233 -2;38987 -2;39651 -2;38643 -1;44098 -1;44361 -1;44492 -1;23859 -1;32994 -1;44854 -1;44953 -1;33712 -2;39660 -2;45234 -2;45380 -2;40489 -1;44498 -1;45873 -1;46083 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13108 B15360.33;22424 B15360.79;25467 B15360.3;31695 B15360.59;32987 B15360.4;28769 B15360.36;35233 B15360.7;38987 B15360.37;39651 B15360.8;28769 B15360.52;35233 B15360.11;38987 B15360.53;39651 B15360.12;38643 B15360.40;44098 B15360.15;44361 B15360.41;44492 B15360.16;23859 B15360.80;32994 B15360.19;44854 B15360.61;44953 B15360.20;33712 B15360.44;39660 B15360.23;45234 B15360.45;45380 B15360.24;33712 B15360.56;39660 B15360.27;45234 B15360.57;45380 B15360.28;40489 B15360.48;44498 B15360.31;45873 B15360.49;46083 B15360.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-523497) 67108864, degreeTerms% "13105 1;13107 -1;26052 -1;28739 -1;31765 -1;33704 -1;28769 -1;35233 -1;38987 -1;39651 -1;37033 -1;38637 -1;39930 -1;40484 -1;38643 -1;44098 -1;44361 -1;44492 -1;31731 -1;38996 -1;45116 -1;45207 -1;33712 -1;39660 -1;45234 -1;45380 -1;39892 -1;44369 -1;45793 -1;45845 -1;40489 -1;44498 -1;45873 -1;46083 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13107 B15360.85;26052 B15360.34;28739 B15360.5;31765 B15360.69;33704 B15360.6;28769 B15360.36;35233 B15360.7;38987 B15360.37;39651 B15360.8;37033 B15360.38;38637 B15360.13;39930 B15360.39;40484 B15360.14;38643 B15360.40;44098 B15360.15;44361 B15360.41;44492 B15360.16;31731 B15360.86;38996 B15360.21;45116 B15360.84;45207 B15360.22;33712 B15360.44;39660 B15360.23;45234 B15360.45;45380 B15360.24;39892 B15360.46;44369 B15360.29;45793 B15360.47;45845 B15360.30;40489 B15360.48;44498 B15360.31;45873 B15360.49;46083 B15360.32"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-523497) 67108864, degreeTerms% "13105 1;13107 -1;26052 -1;28739 -1;31765 -1;33704 -1;28769 -1;35233 -1;38987 -1;39651 -1;37033 -1;38637 -1;39930 -1;40484 -1;38643 -1;44098 -1;44361 -1;44492 -1;31731 -1;38996 -1;45116 -1;45207 -1;33712 -1;39660 -1;45234 -1;45380 -1;39892 -1;44369 -1;45793 -1;45845 -1;40489 -1;44498 -1;45873 -1;46083 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-92013) 4194304, degreeTerms% "13105 1;13106 -1;23241 -1;31650 -1;43840 -1;44840 -1;23859 -1;32994 -1;44854 -1;44953 -1;31731 -2;38996 -2;45116 -2;45207 -2;33712 -2;39660 -2;45234 -2;45380 -2;39892 -1;44369 -1;45793 -1;45845 -1;40489 -1;44498 -1;45873 -1;46083 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13106 B15360.33;23241 B15360.82;31650 B15360.17;43840 B15360.83;44840 B15360.18;23859 B15360.80;32994 B15360.19;44854 B15360.61;44953 B15360.20;31731 B15360.86;38996 B15360.21;45116 B15360.84;45207 B15360.22;33712 B15360.44;39660 B15360.23;45234 B15360.45;45380 B15360.24;31731 B15360.54;38996 B15360.25;45116 B15360.55;45207 B15360.26;33712 B15360.56;39660 B15360.27;45234 B15360.57;45380 B15360.28;39892 B15360.46;44369 B15360.29;45793 B15360.47;45845 B15360.30;40489 B15360.48;44498 B15360.31;45873 B15360.49;46083 B15360.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-142777) 16777216, degreeTerms% "13111 1;13114 -1;22415 -1;23854 -1;25469 -1;32988 -2;28744 -2;33705 -2;35235 -2;39652 -4;38638 -1;40485 -1;44099 -1;44493 -2;31657 -1;44843 -1;44954 -1;38988 -2;45210 -2;45382 -2;44362 -1;45849 -1;46084 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13114 B15360.0;22415 B15360.1;23854 B15360.2;25469 B15360.3;32988 B15360.4;28744 B15360.5;33705 B15360.6;35235 B15360.7;39652 B15360.8;28744 B15360.9;33705 B15360.10;35235 B15360.11;39652 B15360.12;38638 B15360.13;40485 B15360.14;44099 B15360.15;44493 B15360.16;31657 B15360.17;44843 B15360.18;32988 B15360.19;44954 B15360.20;38988 B15360.21;45210 B15360.22;39652 B15360.23;45382 B15360.24;38988 B15360.25;45210 B15360.26;39652 B15360.27;45382 B15360.28;44362 B15360.29;45849 B15360.30;44493 B15360.31;46084 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (796959) 67108864, degreeTerms% "13111 1;13112 -1;23246 -1;23854 -1;31657 -1;32988 -1;31736 -2;33705 -2;38988 -2;39652 -2;39897 -1;40485 -1;44362 -1;44493 -1;43842 -1;44843 -2;44954 -1;45118 -2;45210 -4;45382 -2;45797 -1;45849 -2;46084 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13112 B15360.0;23246 B15360.58;23854 B15360.2;31657 B15360.59;32988 B15360.4;31736 B15360.69;33705 B15360.6;38988 B15360.37;39652 B15360.8;31736 B15360.51;33705 B15360.10;38988 B15360.53;39652 B15360.12;39897 B15360.39;40485 B15360.14;44362 B15360.41;44493 B15360.16;43842 B15360.60;44843 B15360.18;44843 B15360.61;44954 B15360.20;45118 B15360.84;45210 B15360.22;45210 B15360.45;45382 B15360.24;45118 B15360.55;45210 B15360.26;45210 B15360.57;45382 B15360.28;45797 B15360.47;45849 B15360.30;45849 B15360.49;46084 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-142777) 16777216, degreeTerms% "13111 1;13114 -1;22415 -1;25469 -1;31657 -1;32988 -2;28744 -2;35235 -2;38988 -2;39652 -4;38638 -1;44099 -1;44362 -1;44493 -2;23854 -1;44843 -1;44954 -1;33705 -2;45210 -2;45382 -2;40485 -1;45849 -1;46084 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13114 B15360.0;22415 B15360.1;23854 B15360.2;25469 B15360.3;32988 B15360.4;28744 B15360.5;33705 B15360.6;35235 B15360.7;39652 B15360.8;28744 B15360.9;33705 B15360.10;35235 B15360.11;39652 B15360.12;38638 B15360.13;40485 B15360.14;44099 B15360.15;44493 B15360.16;31657 B15360.17;44843 B15360.18;32988 B15360.19;44954 B15360.20;38988 B15360.21;45210 B15360.22;39652 B15360.23;45382 B15360.24;38988 B15360.25;45210 B15360.26;39652 B15360.27;45382 B15360.28;44362 B15360.29;45849 B15360.30;44493 B15360.31;46084 B15360.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (32897) 67108864, degreeTerms% "13111 1;13113 -1;26054 -1;28744 -2;31736 -2;33705 -2;35235 -1;38988 -2;39652 -2;37034 -1;38638 -2;39897 -2;40485 -2;44099 -1;44362 -2;44493 -2;45118 -1;45210 -2;45382 -1;45797 -1;45849 -2;46084 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13113 B15360.85;26054 B15360.34;28744 B15360.5;31736 B15360.69;33705 B15360.6;28744 B15360.36;35235 B15360.7;38988 B15360.37;39652 B15360.8;37034 B15360.38;38638 B15360.13;39897 B15360.39;40485 B15360.14;38638 B15360.40;44099 B15360.15;44362 B15360.41;44493 B15360.16;31736 B15360.86;38988 B15360.21;45118 B15360.84;45210 B15360.22;33705 B15360.44;39652 B15360.23;45210 B15360.45;45382 B15360.24;39897 B15360.46;44362 B15360.29;45797 B15360.47;45849 B15360.30;40485 B15360.48;44493 B15360.31;45849 B15360.49;46084 B15360.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (32897) 67108864, degreeTerms% "13111 1;13113 -1;26054 -1;28744 -2;31736 -2;33705 -2;35235 -1;38988 -2;39652 -2;37034 -1;38638 -2;39897 -2;40485 -2;44099 -1;44362 -2;44493 -2;45118 -1;45210 -2;45382 -1;45797 -1;45849 -2;46084 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (796959) 67108864, degreeTerms% "13111 1;13112 -1;23246 -1;31657 -1;43842 -1;44843 -2;23854 -1;32988 -1;44954 -1;31736 -2;38988 -2;45118 -2;45210 -4;33705 -2;39652 -2;45382 -2;39897 -1;44362 -1;45797 -1;45849 -2;40485 -1;44493 -1;46084 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13112 B15360.0;23246 B15360.58;23854 B15360.2;31657 B15360.59;32988 B15360.4;31736 B15360.69;33705 B15360.6;38988 B15360.37;39652 B15360.8;31736 B15360.51;33705 B15360.10;38988 B15360.53;39652 B15360.12;39897 B15360.39;40485 B15360.14;44362 B15360.41;44493 B15360.16;43842 B15360.60;44843 B15360.18;44843 B15360.61;44954 B15360.20;45118 B15360.84;45210 B15360.22;45210 B15360.45;45382 B15360.24;45118 B15360.55;45210 B15360.26;45210 B15360.57;45382 B15360.28;45797 B15360.47;45849 B15360.30;45849 B15360.49;46084 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-555579) 33554432, degreeTerms% "13115 1;13120 -1;22416 -1;23855 -1;25471 -1;32990 -1;28745 -2;33707 -2;35238 -2;39654 -2;38639 -1;40486 -1;44100 -1;44494 -1;31651 -1;44845 -1;32996 -1;44958 -1;38998 -2;45216 -2;39662 -2;45388 -2;44371 -1;45850 -1;44500 -1;46085 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13120 B15360.33;22416 B15360.1;23855 B15360.2;25471 B15360.3;32990 B15360.4;28745 B15360.5;33707 B15360.6;35238 B15360.7;39654 B15360.8;28745 B15360.9;33707 B15360.10;35238 B15360.11;39654 B15360.12;38639 B15360.13;40486 B15360.14;44100 B15360.15;44494 B15360.16;31651 B15360.17;44845 B15360.18;32996 B15360.19;44958 B15360.20;38998 B15360.21;45216 B15360.22;39662 B15360.23;45388 B15360.24;38998 B15360.25;45216 B15360.26;39662 B15360.27;45388 B15360.28;44371 B15360.29;45850 B15360.30;44500 B15360.31;46085 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1979407) 67108864, degreeTerms% "13115 1;13119 -1;23253 -1;23855 -1;31665 -1;32990 -1;31746 -2;33707 -2;38990 -2;39654 -2;39912 -1;40486 -1;44364 -1;44494 -1;43835 -1;44845 -1;44856 -1;44958 -1;45121 -2;45216 -2;45240 -2;45388 -2;45798 -1;45850 -1;45874 -1;46085 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13119 B15360.33;23253 B15360.58;23855 B15360.2;31665 B15360.59;32990 B15360.4;31746 B15360.35;33707 B15360.6;38990 B15360.37;39654 B15360.8;31746 B15360.70;33707 B15360.10;38990 B15360.53;39654 B15360.12;39912 B15360.39;40486 B15360.14;44364 B15360.41;44494 B15360.16;43835 B15360.83;44845 B15360.18;44856 B15360.61;44958 B15360.20;45121 B15360.72;45216 B15360.22;45240 B15360.45;45388 B15360.24;45121 B15360.78;45216 B15360.26;45240 B15360.57;45388 B15360.28;45798 B15360.47;45850 B15360.30;45874 B15360.49;46085 B15360.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-372517) 67108864, degreeTerms% "13115 1;13118 -1;22425 -1;25471 -1;31665 -1;32990 -1;28770 -2;35238 -2;38990 -2;39654 -2;38644 -1;44100 -1;44364 -1;44494 -1;23860 -1;32996 -1;44856 -1;44958 -1;33714 -2;39662 -2;45240 -2;45388 -2;40491 -1;44500 -1;45874 -1;46085 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13118 B15360.33;22425 B15360.79;25471 B15360.3;31665 B15360.59;32990 B15360.4;28770 B15360.36;35238 B15360.7;38990 B15360.37;39654 B15360.8;28770 B15360.52;35238 B15360.11;38990 B15360.53;39654 B15360.12;38644 B15360.40;44100 B15360.15;44364 B15360.41;44494 B15360.16;23860 B15360.80;32996 B15360.19;44856 B15360.61;44958 B15360.20;33714 B15360.44;39662 B15360.23;45240 B15360.45;45388 B15360.24;33714 B15360.56;39662 B15360.27;45240 B15360.57;45388 B15360.28;40491 B15360.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1308671) 67108864, degreeTerms% "13115 1;13117 -1;26056 -1;28745 -1;31746 -1;33707 -1;28770 -1;35238 -1;38990 -1;39654 -1;37035 -1;38639 -1;39912 -1;40486 -1;38644 -1;44100 -1;44364 -1;44494 -1;31732 -1;38998 -1;45121 -1;45216 -1;33714 -1;39662 -1;45240 -1;45388 -1;39894 -1;44371 -1;45798 -1;45850 -1;40491 -1;44500 -1;45874 -1;46085 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13117 B15360.85;26056 B15360.34;28745 B15360.5;31746 B15360.35;33707 B15360.6;28770 B15360.36;35238 B15360.7;38990 B15360.37;39654 B15360.8;37035 B15360.38;38639 B15360.13;39912 B15360.39;40486 B15360.14;38644 B15360.40;44100 B15360.15;44364 B15360.41;44494 B15360.16;31732 B15360.42;38998 B15360.21;45121 B15360.72;45216 B15360.22;33714 B15360.44;39662 B15360.23;45240 B15360.45;45388 B15360.24;39894 B15360.46;44371 B15360.29;45798 B15360.47;45850 B15360.30;40491 B15360.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1308671) 67108864, degreeTerms% "13115 1;13117 -1;26056 -1;28745 -1;31746 -1;33707 -1;28770 -1;35238 -1;38990 -1;39654 -1;37035 -1;38639 -1;39912 -1;40486 -1;38644 -1;44100 -1;44364 -1;44494 -1;31732 -1;38998 -1;45121 -1;45216 -1;33714 -1;39662 -1;45240 -1;45388 -1;39894 -1;44371 -1;45798 -1;45850 -1;40491 -1;44500 -1;45874 -1;46085 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13117 B15360.85;26056 B15360.34;28745 B15360.5;31746 B15360.35;33707 B15360.6;28770 B15360.36;35238 B15360.7;38990 B15360.37;39654 B15360.8;37035 B15360.38;38639 B15360.13;39912 B15360.39;40486 B15360.14;38644 B15360.40;44100 B15360.15;44364 B15360.41;44494 B15360.16;31732 B15360.42;38998 B15360.21;45121 B15360.72;45216 B15360.22;33714 B15360.44;39662 B15360.23;45240 B15360.45;45388 B15360.24;39894 B15360.46;44371 B15360.29;45798 B15360.47;45850 B15360.30;40491 B15360.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-69939) 8388608, degreeTerms% "13115 1;13116 -1;23242 -1;31651 -1;43835 -1;44845 -1;23860 -1;32996 -1;44856 -1;44958 -1;31732 -2;38998 -2;45121 -2;45216 -2;33714 -2;39662 -2;45240 -2;45388 -2;39894 -1;44371 -1;45798 -1;45850 -1;40491 -1;44500 -1;45874 -1;46085 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13116 B15360.33;23242 B15360.82;31651 B15360.17;43835 B15360.83;44845 B15360.18;23860 B15360.80;32996 B15360.19;44856 B15360.61;44958 B15360.20;31732 B15360.42;38998 B15360.21;45121 B15360.72;45216 B15360.22;33714 B15360.44;39662 B15360.23;45240 B15360.45;45388 B15360.24;31732 B15360.81;38998 B15360.25;45121 B15360.78;45216 B15360.26;33714 B15360.56;39662 B15360.27;45240 B15360.57;45388 B15360.28;39894 B15360.46;44371 B15360.29;45798 B15360.47;45850 B15360.30;40491 B15360.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-526419) 67108864, degreeTerms% "13121 1;13126 -1;22418 -1;23858 -1;25472 -1;32993 -1;28742 -2;33709 -2;35237 -2;39659 -2;38640 -1;40487 -1;44101 -1;44497 -1;31658 -1;44844 -1;32999 -1;44955 -1;39003 -2;45213 -2;39667 -2;45385 -2;44375 -1;45852 -1;44504 -1;46086 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13126 B15360.33;22418 B15360.1;23858 B15360.2;25472 B15360.3;32993 B15360.4;28742 B15360.5;33709 B15360.6;35237 B15360.7;39659 B15360.8;28742 B15360.9;33709 B15360.10;35237 B15360.11;39659 B15360.12;38640 B15360.13;40487 B15360.14;44101 B15360.15;44497 B15360.16;31658 B15360.17;44844 B15360.18;32999 B15360.19;44955 B15360.20;39003 B15360.21;45213 B15360.22;39667 B15360.23;45385 B15360.24;39003 B15360.25;45213 B15360.26;39667 B15360.27;45385 B15360.28;44375 B15360.29;45852 B15360.30;44504 B15360.31;46086 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (266211) 67108864, degreeTerms% "13121 1;13125 -1;23275 -1;23858 -1;31696 -1;32993 -1;31763 -2;33709 -2;38995 -2;39659 -2;39931 -1;40487 -1;44368 -1;44497 -1;43847 -1;44844 -1;44855 -1;44955 -1;45119 -2;45213 -2;45237 -2;45385 -2;45799 -1;45852 -1;45876 -1;46086 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13125 B15360.33;23275 B15360.58;23858 B15360.2;31696 B15360.59;32993 B15360.4;31763 B15360.35;33709 B15360.6;38995 B15360.37;39659 B15360.8;31763 B15360.70;33709 B15360.10;38995 B15360.53;39659 B15360.12;39931 B15360.39;40487 B15360.14;44368 B15360.41;44497 B15360.16;43847 B15360.83;44844 B15360.18;44855 B15360.61;44955 B15360.20;45119 B15360.72;45213 B15360.22;45237 B15360.45;45385 B15360.24;45119 B15360.78;45213 B15360.26;45237 B15360.57;45385 B15360.28;45799 B15360.47;45852 B15360.30;45876 B15360.49;46086 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-27051) 33554432, degreeTerms% "13121 1;13124 -1;22427 -1;25472 -1;31696 -1;32993 -1;28762 -2;35237 -2;38995 -2;39659 -2;38645 -1;44101 -1;44368 -1;44497 -1;23862 -1;32999 -1;44855 -1;44955 -1;33716 -2;39667 -2;45237 -2;45385 -2;40492 -1;44504 -1;45876 -1;46086 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13124 B15360.33;22427 B15360.79;25472 B15360.3;31696 B15360.59;32993 B15360.4;28762 B15360.36;35237 B15360.7;38995 B15360.37;39659 B15360.8;28762 B15360.52;35237 B15360.11;38995 B15360.53;39659 B15360.12;38645 B15360.40;44101 B15360.15;44368 B15360.41;44497 B15360.16;23862 B15360.80;32999 B15360.19;44855 B15360.61;44955 B15360.20;33716 B15360.44;39667 B15360.23;45237 B15360.45;45385 B15360.24;33716 B15360.56;39667 B15360.27;45237 B15360.57;45385 B15360.28;40492 B15360.48;44504 B15360.31;45876 B15360.49;46086 B15360.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (30525) 16777216, degreeTerms% "13121 1;13123 -1;26040 -1;28742 -1;31763 -1;33709 -1;28762 -1;35237 -1;38995 -1;39659 -1;37013 -1;38640 -1;39931 -1;40487 -1;38645 -1;44101 -1;44368 -1;44497 -1;31735 -1;39003 -1;45119 -1;45213 -1;33716 -1;39667 -1;45237 -1;45385 -1;39898 -1;44375 -1;45799 -1;45852 -1;40492 -1;44504 -1;45876 -1;46086 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13123 B15360.85;26040 B15360.34;28742 B15360.5;31763 B15360.35;33709 B15360.6;28762 B15360.36;35237 B15360.7;38995 B15360.37;39659 B15360.8;37013 B15360.38;38640 B15360.13;39931 B15360.39;40487 B15360.14;38645 B15360.40;44101 B15360.15;44368 B15360.41;44497 B15360.16;31735 B15360.42;39003 B15360.21;45119 B15360.72;45213 B15360.22;33716 B15360.44;39667 B15360.23;45237 B15360.45;45385 B15360.24;39898 B15360.46;44375 B15360.29;45799 B15360.47;45852 B15360.30;40492 B15360.48;44504 B15360.31;45876 B15360.49;46086 B15360.32"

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

noncomputable def row6 : WeightedRow := ⟨mkRat (30525) 16777216, degreeTerms% "13121 1;13123 -1;26040 -1;28742 -1;31763 -1;33709 -1;28762 -1;35237 -1;38995 -1;39659 -1;37013 -1;38640 -1;39931 -1;40487 -1;38645 -1;44101 -1;44368 -1;44497 -1;31735 -1;39003 -1;45119 -1;45213 -1;33716 -1;39667 -1;45237 -1;45385 -1;39898 -1;44375 -1;45799 -1;45852 -1;40492 -1;44504 -1;45876 -1;46086 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1072569) 67108864, degreeTerms% "13121 1;13122 -1;23248 -1;31658 -1;43847 -1;44844 -1;23862 -1;32999 -1;44855 -1;44955 -1;31735 -2;39003 -2;45119 -2;45213 -2;33716 -2;39667 -2;45237 -2;45385 -2;39898 -1;44375 -1;45799 -1;45852 -1;40492 -1;44504 -1;45876 -1;46086 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13122 B15360.33;23248 B15360.82;31658 B15360.17;43847 B15360.83;44844 B15360.18;23862 B15360.80;32999 B15360.19;44855 B15360.61;44955 B15360.20;31735 B15360.42;39003 B15360.21;45119 B15360.72;45213 B15360.22;33716 B15360.44;39667 B15360.23;45237 B15360.45;45385 B15360.24;31735 B15360.81;39003 B15360.25;45119 B15360.78;45213 B15360.26;33716 B15360.56;39667 B15360.27;45237 B15360.57;45385 B15360.28;39898 B15360.46;44375 B15360.29;45799 B15360.47;45852 B15360.30;40492 B15360.48;44504 B15360.31;45876 B15360.49;46086 B15360.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-639435) 67108864, degreeTerms% "13127 1;13130 -1;22428 -1;23863 -1;25477 -1;33005 -2;28772 -2;33725 -2;35249 -2;39675 -4;38648 -1;40495 -1;44102 -1;44505 -2;31659 -1;44861 -1;44965 -1;39011 -2;45261 -2;45406 -2;44382 -1;45877 -1;46087 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13130 B15360.0;22428 B15360.1;23863 B15360.2;25477 B15360.3;33005 B15360.4;28772 B15360.5;33725 B15360.6;35249 B15360.7;39675 B15360.8;28772 B15360.9;33725 B15360.10;35249 B15360.11;39675 B15360.12;38648 B15360.13;40495 B15360.14;44102 B15360.15;44505 B15360.16;31659 B15360.17;44861 B15360.18;33005 B15360.19;44965 B15360.20;39011 B15360.21;45261 B15360.22;39675 B15360.23;45406 B15360.24;39011 B15360.25;45261 B15360.26;39675 B15360.27;45406 B15360.28;44382 B15360.29;45877 B15360.30;44505 B15360.31;46087 B15360.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-636647) 67108864, degreeTerms% "13127 1;13128 -1;23249 -1;23863 -1;31659 -1;33005 -1;31738 -2;33725 -2;39011 -2;39675 -2;39909 -1;40495 -1;44382 -1;44505 -1;43834 -1;44861 -2;44965 -1;45126 -2;45261 -4;45406 -2;45809 -1;45877 -2;46087 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13128 B15360.0;23249 B15360.58;23863 B15360.2;31659 B15360.59;33005 B15360.4;31738 B15360.35;33725 B15360.6;39011 B15360.37;39675 B15360.8;31738 B15360.70;33725 B15360.10;39011 B15360.53;39675 B15360.12;39909 B15360.39;40495 B15360.14;44382 B15360.41;44505 B15360.16;43834 B15360.60;44861 B15360.18;44861 B15360.61;44965 B15360.20;45126 B15360.43;45261 B15360.22;45261 B15360.45;45406 B15360.24;45126 B15360.87;45261 B15360.26;45261 B15360.57;45406 B15360.28;45809 B15360.47;45877 B15360.30;45877 B15360.49;46087 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-639435) 67108864, degreeTerms% "13127 1;13130 -1;22428 -1;25477 -1;31659 -1;33005 -2;28772 -2;35249 -2;39011 -2;39675 -4;38648 -1;44102 -1;44382 -1;44505 -2;23863 -1;44861 -1;44965 -1;33725 -2;45261 -2;45406 -2;40495 -1;45877 -1;46087 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13130 B15360.0;22428 B15360.1;23863 B15360.2;25477 B15360.3;33005 B15360.4;28772 B15360.5;33725 B15360.6;35249 B15360.7;39675 B15360.8;28772 B15360.9;33725 B15360.10;35249 B15360.11;39675 B15360.12;38648 B15360.13;40495 B15360.14;44102 B15360.15;44505 B15360.16;31659 B15360.17;44861 B15360.18;33005 B15360.19;44965 B15360.20;39011 B15360.21;45261 B15360.22;39675 B15360.23;45406 B15360.24;39011 B15360.25;45261 B15360.26;39675 B15360.27;45406 B15360.28;44382 B15360.29;45877 B15360.30;44505 B15360.31;46087 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-119095) 16777216, degreeTerms% "13127 1;13129 -1;26060 -1;28772 -2;31738 -2;33725 -2;35249 -1;39011 -2;39675 -2;37036 -1;38648 -2;39909 -2;40495 -2;44102 -1;44382 -2;44505 -2;45126 -1;45261 -2;45406 -1;45809 -1;45877 -2;46087 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13129 B15360.85;26060 B15360.34;28772 B15360.5;31738 B15360.35;33725 B15360.6;28772 B15360.36;35249 B15360.7;39011 B15360.37;39675 B15360.8;37036 B15360.38;38648 B15360.13;39909 B15360.39;40495 B15360.14;38648 B15360.40;44102 B15360.15;44382 B15360.41;44505 B15360.16;31738 B15360.42;39011 B15360.21;45126 B15360.43;45261 B15360.22;33725 B15360.44;39675 B15360.23;45261 B15360.45;45406 B15360.24;39909 B15360.46;44382 B15360.29;45809 B15360.47;45877 B15360.30;40495 B15360.48;44505 B15360.31;45877 B15360.49;46087 B15360.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-119095) 16777216, degreeTerms% "13127 1;13129 -1;26060 -1;28772 -2;31738 -2;33725 -2;35249 -1;39011 -2;39675 -2;37036 -1;38648 -2;39909 -2;40495 -2;44102 -1;44382 -2;44505 -2;45126 -1;45261 -2;45406 -1;45809 -1;45877 -2;46087 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-636647) 67108864, degreeTerms% "13127 1;13128 -1;23249 -1;31659 -1;43834 -1;44861 -2;23863 -1;33005 -1;44965 -1;31738 -2;39011 -2;45126 -2;45261 -4;33725 -2;39675 -2;45406 -2;39909 -1;44382 -1;45809 -1;45877 -2;40495 -1;44505 -1;46087 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13128 B15360.0;23249 B15360.58;23863 B15360.2;31659 B15360.59;33005 B15360.4;31738 B15360.35;33725 B15360.6;39011 B15360.37;39675 B15360.8;31738 B15360.70;33725 B15360.10;39011 B15360.53;39675 B15360.12;39909 B15360.39;40495 B15360.14;44382 B15360.41;44505 B15360.16;43834 B15360.60;44861 B15360.18;44861 B15360.61;44965 B15360.20;45126 B15360.43;45261 B15360.22;45261 B15360.45;45406 B15360.24;45126 B15360.87;45261 B15360.26;45261 B15360.57;45406 B15360.28;45809 B15360.47;45877 B15360.30;45877 B15360.49;46087 B15360.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-226497) 8388608, degreeTerms% "13131 1;13134 -1;22430 -1;23866 -1;25478 -1;33008 -2;28763 -2;33727 -2;35248 -2;39680 -4;38649 -1;40496 -1;44103 -1;44508 -2;31666 -1;44859 -1;44961 -1;39016 -2;45255 -2;45402 -2;44386 -1;45879 -1;46088 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13134 B15360.0;22430 B15360.1;23866 B15360.2;25478 B15360.3;33008 B15360.4;28763 B15360.5;33727 B15360.6;35248 B15360.7;39680 B15360.8;28763 B15360.9;33727 B15360.10;35248 B15360.11;39680 B15360.12;38649 B15360.13;40496 B15360.14;44103 B15360.15;44508 B15360.16;31666 B15360.17;44859 B15360.18;33008 B15360.19;44961 B15360.20;39016 B15360.21;45255 B15360.22;39680 B15360.23;45402 B15360.24;39016 B15360.25;45255 B15360.26;39680 B15360.27;45402 B15360.28;44386 B15360.29;45879 B15360.30;44508 B15360.31;46088 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-520003) 67108864, degreeTerms% "13131 1;13132 -1;23255 -1;23866 -1;31666 -1;33008 -1;31742 -2;33727 -2;39016 -2;39680 -2;39913 -1;40496 -1;44386 -1;44508 -1;43839 -1;44859 -2;44961 -1;45124 -2;45255 -4;45402 -2;45810 -1;45879 -2;46088 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13132 B15360.0;23255 B15360.58;23866 B15360.2;31666 B15360.59;33008 B15360.4;31742 B15360.35;33727 B15360.6;39016 B15360.37;39680 B15360.8;31742 B15360.70;33727 B15360.10;39016 B15360.53;39680 B15360.12;39913 B15360.39;40496 B15360.14;44386 B15360.41;44508 B15360.16;43839 B15360.60;44859 B15360.18;44859 B15360.61;44961 B15360.20;45124 B15360.43;45255 B15360.22;45255 B15360.45;45402 B15360.24;45124 B15360.87;45255 B15360.26;45255 B15360.57;45402 B15360.28;45810 B15360.47;45879 B15360.30;45879 B15360.49;46088 B15360.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-226497) 8388608, degreeTerms% "13131 1;13134 -1;22430 -1;25478 -1;31666 -1;33008 -2;28763 -2;35248 -2;39016 -2;39680 -4;38649 -1;44103 -1;44386 -1;44508 -2;23866 -1;44859 -1;44961 -1;33727 -2;45255 -2;45402 -2;40496 -1;45879 -1;46088 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13134 B15360.0;22430 B15360.1;23866 B15360.2;25478 B15360.3;33008 B15360.4;28763 B15360.5;33727 B15360.6;35248 B15360.7;39680 B15360.8;28763 B15360.9;33727 B15360.10;35248 B15360.11;39680 B15360.12;38649 B15360.13;40496 B15360.14;44103 B15360.15;44508 B15360.16;31666 B15360.17;44859 B15360.18;33008 B15360.19;44961 B15360.20;39016 B15360.21;45255 B15360.22;39680 B15360.23;45402 B15360.24;39016 B15360.25;45255 B15360.26;39680 B15360.27;45402 B15360.28;44386 B15360.29;45879 B15360.30;44508 B15360.31;46088 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-481713) 33554432, degreeTerms% "13131 1;13133 -1;26042 -1;28763 -2;31742 -2;33727 -2;35248 -1;39016 -2;39680 -2;37014 -1;38649 -2;39913 -2;40496 -2;44103 -1;44386 -2;44508 -2;45124 -1;45255 -2;45402 -1;45810 -1;45879 -2;46088 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13133 B15360.85;26042 B15360.34;28763 B15360.5;31742 B15360.35;33727 B15360.6;28763 B15360.36;35248 B15360.7;39016 B15360.37;39680 B15360.8;37014 B15360.38;38649 B15360.13;39913 B15360.39;40496 B15360.14;38649 B15360.40;44103 B15360.15;44386 B15360.41;44508 B15360.16;31742 B15360.42;39016 B15360.21;45124 B15360.43;45255 B15360.22;33727 B15360.44;39680 B15360.23;45255 B15360.45;45402 B15360.24;39913 B15360.46;44386 B15360.29;45810 B15360.47;45879 B15360.30;40496 B15360.48;44508 B15360.31;45879 B15360.49;46088 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-481713) 33554432, degreeTerms% "13131 1;13133 -1;26042 -1;28763 -2;31742 -2;33727 -2;35248 -1;39016 -2;39680 -2;37014 -1;38649 -2;39913 -2;40496 -2;44103 -1;44386 -2;44508 -2;45124 -1;45255 -2;45402 -1;45810 -1;45879 -2;46088 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-520003) 67108864, degreeTerms% "13131 1;13132 -1;23255 -1;31666 -1;43839 -1;44859 -2;23866 -1;33008 -1;44961 -1;31742 -2;39016 -2;45124 -2;45255 -4;33727 -2;39680 -2;45402 -2;39913 -1;44386 -1;45810 -1;45879 -2;40496 -1;44508 -1;46088 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13132 B15360.0;23255 B15360.58;23866 B15360.2;31666 B15360.59;33008 B15360.4;31742 B15360.35;33727 B15360.6;39016 B15360.37;39680 B15360.8;31742 B15360.70;33727 B15360.10;39016 B15360.53;39680 B15360.12;39913 B15360.39;40496 B15360.14;44386 B15360.41;44508 B15360.16;43839 B15360.60;44859 B15360.18;44859 B15360.61;44961 B15360.20;45124 B15360.43;45255 B15360.22;45255 B15360.45;45402 B15360.24;45124 B15360.87;45255 B15360.26;45255 B15360.57;45402 B15360.28;45810 B15360.47;45879 B15360.30;45879 B15360.49;46088 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1369) 67108864, degreeTerms% "13135 1;13138 -1;22434 -1;23870 -1;25479 -1;33015 -2;28760 -2;33734 -2;35246 -2;39695 -4;38652 -1;40498 -1;44104 -1;44517 -2;31697 -1;44858 -1;44959 -1;39031 -2;45252 -2;45400 -2;44399 -1;45883 -1;46089 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13138 B15360.0;22434 B15360.1;23870 B15360.2;25479 B15360.3;33015 B15360.4;28760 B15360.5;33734 B15360.6;35246 B15360.7;39695 B15360.8;28760 B15360.9;33734 B15360.10;35246 B15360.11;39695 B15360.12;38652 B15360.13;40498 B15360.14;44104 B15360.15;44517 B15360.16;31697 B15360.17;44858 B15360.18;33015 B15360.19;44959 B15360.20;39031 B15360.21;45252 B15360.22;39695 B15360.23;45400 B15360.24;39031 B15360.25;45252 B15360.26;39695 B15360.27;45400 B15360.28;44399 B15360.29;45883 B15360.30;44517 B15360.31;46089 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-191885) 33554432, degreeTerms% "13135 1;13136 -1;23279 -1;23870 -1;31697 -1;33015 -1;31760 -2;33734 -2;39031 -2;39695 -2;39934 -1;40498 -1;44399 -1;44517 -1;43862 -1;44858 -2;44959 -1;45122 -2;45252 -4;45400 -2;45811 -1;45883 -2;46089 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13136 B15360.0;23279 B15360.58;23870 B15360.2;31697 B15360.59;33015 B15360.4;31760 B15360.35;33734 B15360.6;39031 B15360.37;39695 B15360.8;31760 B15360.70;33734 B15360.10;39031 B15360.53;39695 B15360.12;39934 B15360.39;40498 B15360.14;44399 B15360.41;44517 B15360.16;43862 B15360.60;44858 B15360.18;44858 B15360.61;44959 B15360.20;45122 B15360.43;45252 B15360.22;45252 B15360.45;45400 B15360.24;45122 B15360.87;45252 B15360.26;45252 B15360.57;45400 B15360.28;45811 B15360.47;45883 B15360.30;45883 B15360.49;46089 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1369) 67108864, degreeTerms% "13135 1;13138 -1;22434 -1;25479 -1;31697 -1;33015 -2;28760 -2;35246 -2;39031 -2;39695 -4;38652 -1;44104 -1;44399 -1;44517 -2;23870 -1;44858 -1;44959 -1;33734 -2;45252 -2;45400 -2;40498 -1;45883 -1;46089 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13138 B15360.0;22434 B15360.1;23870 B15360.2;25479 B15360.3;33015 B15360.4;28760 B15360.5;33734 B15360.6;35246 B15360.7;39695 B15360.8;28760 B15360.9;33734 B15360.10;35246 B15360.11;39695 B15360.12;38652 B15360.13;40498 B15360.14;44104 B15360.15;44517 B15360.16;31697 B15360.17;44858 B15360.18;33015 B15360.19;44959 B15360.20;39031 B15360.21;45252 B15360.22;39695 B15360.23;45400 B15360.24;39031 B15360.25;45252 B15360.26;39695 B15360.27;45400 B15360.28;44399 B15360.29;45883 B15360.30;44517 B15360.31;46089 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-54677) 67108864, degreeTerms% "13135 1;13137 -1;26037 -1;28760 -2;31760 -2;33734 -2;35246 -1;39031 -2;39695 -2;37009 -1;38652 -2;39934 -2;40498 -2;44104 -1;44399 -2;44517 -2;45122 -1;45252 -2;45400 -1;45811 -1;45883 -2;46089 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13137 B15360.85;26037 B15360.34;28760 B15360.5;31760 B15360.35;33734 B15360.6;28760 B15360.36;35246 B15360.7;39031 B15360.37;39695 B15360.8;37009 B15360.38;38652 B15360.13;39934 B15360.39;40498 B15360.14;38652 B15360.40;44104 B15360.15;44399 B15360.41;44517 B15360.16;31760 B15360.42;39031 B15360.21;45122 B15360.43;45252 B15360.22;33734 B15360.44;39695 B15360.23;45252 B15360.45;45400 B15360.24;39934 B15360.46;44399 B15360.29;45811 B15360.47;45883 B15360.30;40498 B15360.48;44517 B15360.31;45883 B15360.49;46089 B15360.32"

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-54677) 67108864, degreeTerms% "13135 1;13137 -1;26037 -1;28760 -2;31760 -2;33734 -2;35246 -1;39031 -2;39695 -2;37009 -1;38652 -2;39934 -2;40498 -2;44104 -1;44399 -2;44517 -2;45122 -1;45252 -2;45400 -1;45811 -1;45883 -2;46089 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-191885) 33554432, degreeTerms% "13135 1;13136 -1;23279 -1;31697 -1;43862 -1;44858 -2;23870 -1;33015 -1;44959 -1;31760 -2;39031 -2;45122 -2;45252 -4;33734 -2;39695 -2;45400 -2;39934 -1;44399 -1;45811 -1;45883 -2;40498 -1;44517 -1;46089 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13136 B15360.0;23279 B15360.58;23870 B15360.2;31697 B15360.59;33015 B15360.4;31760 B15360.35;33734 B15360.6;39031 B15360.37;39695 B15360.8;31760 B15360.70;33734 B15360.10;39031 B15360.53;39695 B15360.12;39934 B15360.39;40498 B15360.14;44399 B15360.41;44517 B15360.16;43862 B15360.60;44858 B15360.18;44858 B15360.61;44959 B15360.20;45122 B15360.43;45252 B15360.22;45252 B15360.45;45400 B15360.24;45122 B15360.87;45252 B15360.26;45252 B15360.57;45400 B15360.28;45811 B15360.47;45883 B15360.30;45883 B15360.49;46089 B15360.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1255941) 67108864, degreeTerms% "13139 1;13144 -1;22435 -1;23871 -1;25538 -1;33016 -1;28853 -2;33740 -2;35413 -2;39696 -2;38661 -1;40504 -1;44106 -1;44518 -1;32495 -1;44865 -1;35558 -1;45030 -1;41090 -2;45262 -2;41778 -2;45576 -2;45697 -1;45968 -1;46052 -1;46149 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13144 B15360.88;22435 B15360.89;23871 B15360.90;25538 B15360.91;33016 B15360.92;28853 B15360.93;33740 B15360.94;35413 B15360.95;39696 B15360.96;28853 B15360.97;33740 B15360.98;35413 B15360.99;39696 B15360.100;38661 B15360.101;40504 B15360.102;44106 B15360.103;44518 B15360.104;32495 B15360.105;44865 B15360.106;35558 B15360.107;45030 B15360.108;41090 B15360.109;45262 B15360.110;41778 B15360.111;45576 B15360.112;41090 B15360.113;45262 B15360.114;41778 B15360.115;45576 B15360.116;45697 B15360.117;45968 B15360.118;46052 B15360.119;46149 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-17) 1024, degreeTerms% "13139 1;13143 -1;23280 -1;23871 -1;31698 -1;33016 -1;31769 -2;33740 -2;39032 -2;39696 -2;39943 -1;40504 -1;44400 -1;44518 -1;43873 -1;44865 -1;44945 -1;45030 -1;45196 -2;45262 -2;45483 -2;45576 -2;45884 -1;45968 -1;46090 -1;46149 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13143 B15360.88;23280 B15360.121;23871 B15360.90;31698 B15360.122;33016 B15360.92;31769 B15360.123;33740 B15360.94;39032 B15360.124;39696 B15360.96;31769 B15360.125;33740 B15360.98;39032 B15360.126;39696 B15360.100;39943 B15360.127;40504 B15360.102;44400 B15360.128;44518 B15360.104;43873 B15360.129;44865 B15360.106;44945 B15360.130;45030 B15360.108;45196 B15360.131;45262 B15360.110;45483 B15360.132;45576 B15360.112;45196 B15360.133;45262 B15360.114;45483 B15360.134;45576 B15360.116;45884 B15360.135;45968 B15360.118;46090 B15360.136;46149 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-343027) 16777216, degreeTerms% "13139 1;13142 -1;24396 -1;25538 -1;31698 -1;33016 -1;32842 -2;35413 -2;39032 -2;39696 -2;43972 -1;44106 -1;44400 -1;44518 -1;33013 -1;35558 -1;44945 -1;45030 -1;41334 -2;41778 -2;45483 -2;45576 -2;45868 -1;46052 -1;46090 -1;46149 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13142 B15360.88;24396 B15360.137;25538 B15360.91;31698 B15360.122;33016 B15360.92;32842 B15360.138;35413 B15360.95;39032 B15360.124;39696 B15360.96;32842 B15360.139;35413 B15360.99;39032 B15360.126;39696 B15360.100;43972 B15360.140;44106 B15360.103;44400 B15360.128;44518 B15360.104;33013 B15360.141;35558 B15360.107;44945 B15360.130;45030 B15360.108;41334 B15360.142;41778 B15360.111;45483 B15360.132;45576 B15360.112;41334 B15360.143;41778 B15360.115;45483 B15360.134;45576 B15360.116;45868 B15360.144;46052 B15360.119;46090 B15360.136;46149 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-434445) 33554432, degreeTerms% "13139 1;13141 -1;26811 -1;28853 -1;31769 -1;33740 -1;32842 -1;35413 -1;39032 -1;39696 -1;38182 -1;38661 -1;39943 -1;40504 -1;43972 -1;44106 -1;44400 -1;44518 -1;39022 -1;41090 -1;45196 -1;45262 -1;41334 -1;41778 -1;45483 -1;45576 -1;45655 -1;45697 -1;45884 -1;45968 -1;45868 -1;46052 -1;46090 -1;46149 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13141 B15360.145;26811 B15360.146;28853 B15360.93;31769 B15360.123;33740 B15360.94;32842 B15360.138;35413 B15360.95;39032 B15360.124;39696 B15360.96;38182 B15360.147;38661 B15360.101;39943 B15360.127;40504 B15360.102;43972 B15360.140;44106 B15360.103;44400 B15360.128;44518 B15360.104;39022 B15360.148;41090 B15360.109;45196 B15360.131;45262 B15360.110;41334 B15360.142;41778 B15360.111;45483 B15360.132;45576 B15360.112;45655 B15360.149;45697 B15360.117;45884 B15360.135;45968 B15360.118;45868 B15360.144;46052 B15360.119;46090 B15360.136;46149 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-434445) 33554432, degreeTerms% "13139 1;13141 -1;26811 -1;28853 -1;31769 -1;33740 -1;32842 -1;35413 -1;39032 -1;39696 -1;38182 -1;38661 -1;39943 -1;40504 -1;43972 -1;44106 -1;44400 -1;44518 -1;39022 -1;41090 -1;45196 -1;45262 -1;41334 -1;41778 -1;45483 -1;45576 -1;45655 -1;45697 -1;45884 -1;45968 -1;45868 -1;46052 -1;46090 -1;46149 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1057763) 67108864, degreeTerms% "13139 1;13140 -1;30928 -1;32495 -1;43873 -1;44865 -1;33013 -1;35558 -1;44945 -1;45030 -1;39022 -2;41090 -2;45196 -2;45262 -2;41334 -2;41778 -2;45483 -2;45576 -2;45655 -1;45697 -1;45884 -1;45968 -1;45868 -1;46052 -1;46090 -1;46149 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13140 B15360.88;30928 B15360.150;32495 B15360.105;43873 B15360.129;44865 B15360.106;33013 B15360.141;35558 B15360.107;44945 B15360.130;45030 B15360.108;39022 B15360.148;41090 B15360.109;45196 B15360.131;45262 B15360.110;41334 B15360.142;41778 B15360.111;45483 B15360.132;45576 B15360.112;39022 B15360.151;41090 B15360.113;45196 B15360.133;45262 B15360.114;41334 B15360.143;41778 B15360.115;45483 B15360.134;45576 B15360.116;45655 B15360.149;45697 B15360.117;45884 B15360.135;45968 B15360.118;45868 B15360.144;46052 B15360.119;46090 B15360.136;46149 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15408
end
