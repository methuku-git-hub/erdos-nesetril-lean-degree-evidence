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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16128
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-235025) 16777216, degreeTerms% "13895 1;13898 -1;26272 -1;29436 -1;31841 -1;34220 -1;29985 -1;35976 -1;39837 -1;40223 -1;37177 -1;39618 -1;40059 -1;40703 -1;41536 -1;44483 -1;44612 -1;44690 -1;33739 -1;41340 -1;45241 -1;45506 -1;36453 -1;42448 -1;45767 -1;46290 -1;42268 -1;46483 -1;46609 -1;46702 -1;43126 -1;46872 -1;46936 -1;47024 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13898 B16128.0;26272 B16128.1;29436 B16128.2;31841 B16128.3;34220 B16128.4;29985 B16128.5;35976 B16128.6;39837 B16128.7;40223 B16128.8;37177 B16128.9;39618 B16128.10;40059 B16128.11;40703 B16128.12;41536 B16128.13;44483 B16128.14;44612 B16128.15;44690 B16128.16;33739 B16128.17;41340 B16128.18;45241 B16128.19;45506 B16128.20;36453 B16128.21;42448 B16128.22;45767 B16128.23;46290 B16128.24;42268 B16128.25;46483 B16128.26;46609 B16128.27;46702 B16128.28;43126 B16128.29;46872 B16128.30;46936 B16128.31;47024 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-235025) 16777216, degreeTerms% "13895 1;13898 -1;26272 -1;29436 -1;31841 -1;34220 -1;29985 -1;35976 -1;39837 -1;40223 -1;37177 -1;39618 -1;40059 -1;40703 -1;41536 -1;44483 -1;44612 -1;44690 -1;33739 -1;41340 -1;45241 -1;45506 -1;36453 -1;42448 -1;45767 -1;46290 -1;42268 -1;46483 -1;46609 -1;46702 -1;43126 -1;46872 -1;46936 -1;47024 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (329027) 67108864, degreeTerms% "13895 1;13897 -1;30324 -1;31541 -1;31914 -1;34460 -1;37177 -2;39618 -2;40059 -2;40703 -2;41536 -1;44483 -1;44612 -1;44690 -1;39925 -1;45625 -1;45774 -1;45895 -1;42268 -2;46483 -2;46609 -2;46702 -2;43126 -1;46872 -1;46936 -1;47024 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13897 B16128.33;30324 B16128.34;31541 B16128.35;31914 B16128.36;34460 B16128.37;37177 B16128.9;39618 B16128.10;40059 B16128.11;40703 B16128.12;37177 B16128.38;39618 B16128.39;40059 B16128.40;40703 B16128.41;41536 B16128.13;44483 B16128.14;44612 B16128.15;44690 B16128.16;39925 B16128.42;45625 B16128.43;45774 B16128.44;45895 B16128.45;42268 B16128.25;46483 B16128.26;46609 B16128.27;46702 B16128.28;42268 B16128.46;46483 B16128.47;46609 B16128.48;46702 B16128.49;43126 B16128.29;46872 B16128.30;46936 B16128.31;47024 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-381801) 16777216, degreeTerms% "13895 1;13896 -1;31016 -1;38415 -1;43965 -1;44986 -1;33739 -2;41340 -2;45241 -2;45506 -2;36453 -1;42448 -1;45767 -1;46290 -1;39925 -1;45625 -1;45774 -1;45895 -1;42268 -2;46483 -2;46609 -2;46702 -2;43126 -1;46872 -1;46936 -1;47024 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13896 B16128.33;31016 B16128.50;38415 B16128.51;43965 B16128.52;44986 B16128.53;33739 B16128.17;41340 B16128.18;45241 B16128.19;45506 B16128.20;33739 B16128.54;41340 B16128.55;45241 B16128.56;45506 B16128.57;36453 B16128.21;42448 B16128.22;45767 B16128.23;46290 B16128.24;39925 B16128.42;45625 B16128.43;45774 B16128.44;45895 B16128.45;42268 B16128.25;46483 B16128.26;46609 B16128.27;46702 B16128.28;42268 B16128.46;46483 B16128.47;46609 B16128.48;46702 B16128.49;43126 B16128.29;46872 B16128.30;46936 B16128.31;47024 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-53545) 4194304, degreeTerms% "13901 1;13906 -1;23088 -1;24027 -1;29437 -2;34222 -2;35971 -1;40224 -1;31543 -1;34463 -1;39621 -2;40705 -2;44485 -1;44691 -1;38397 -1;44968 -1;41329 -2;45496 -2;42441 -1;46282 -1;45626 -1;45897 -1;46484 -2;46703 -2;46873 -1;47025 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13906 B16128.33;23088 B16128.58;24027 B16128.59;29437 B16128.2;34222 B16128.4;29437 B16128.60;34222 B16128.61;35971 B16128.6;40224 B16128.8;31543 B16128.35;34463 B16128.37;39621 B16128.10;40705 B16128.12;39621 B16128.39;40705 B16128.41;44485 B16128.14;44691 B16128.16;38397 B16128.51;44968 B16128.53;41329 B16128.18;45496 B16128.20;41329 B16128.55;45496 B16128.57;42441 B16128.22;46282 B16128.24;45626 B16128.43;45897 B16128.45;46484 B16128.26;46703 B16128.28;46484 B16128.47;46703 B16128.49;46873 B16128.30;47025 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-156211) 33554432, degreeTerms% "13901 1;13905 -1;23360 -1;24027 -1;31842 -2;34222 -2;39838 -1;40224 -1;31916 -1;34463 -1;40061 -2;40705 -2;44613 -1;44691 -1;43951 -1;44968 -1;45235 -2;45496 -2;45764 -1;46282 -1;45776 -1;45897 -1;46611 -2;46703 -2;46937 -1;47025 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13905 B16128.33;23360 B16128.62;24027 B16128.59;31842 B16128.3;34222 B16128.4;31842 B16128.63;34222 B16128.61;39838 B16128.7;40224 B16128.8;31916 B16128.36;34463 B16128.37;40061 B16128.11;40705 B16128.12;40061 B16128.40;40705 B16128.41;44613 B16128.15;44691 B16128.16;43951 B16128.52;44968 B16128.53;45235 B16128.19;45496 B16128.20;45235 B16128.56;45496 B16128.57;45764 B16128.23;46282 B16128.24;45776 B16128.64;45897 B16128.45;46611 B16128.27;46703 B16128.28;46611 B16128.48;46703 B16128.49;46937 B16128.31;47025 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (288679) 16777216, degreeTerms% "13901 1;13904 -1;26268 -1;29437 -1;31842 -1;34222 -1;29983 -1;35971 -1;39838 -1;40224 -1;37181 -1;39621 -1;40061 -1;40705 -1;41538 -1;44485 -1;44613 -1;44691 -1;33718 -1;41329 -1;45235 -1;45496 -1;36449 -1;42441 -1;45764 -1;46282 -1;42256 -1;46484 -1;46611 -1;46703 -1;43122 -1;46873 -1;46937 -1;47025 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13904 B16128.0;26268 B16128.1;29437 B16128.2;31842 B16128.3;34222 B16128.4;29983 B16128.5;35971 B16128.6;39838 B16128.7;40224 B16128.8;37181 B16128.9;39621 B16128.10;40061 B16128.11;40705 B16128.12;41538 B16128.13;44485 B16128.14;44613 B16128.15;44691 B16128.16;33718 B16128.17;41329 B16128.18;45235 B16128.19;45496 B16128.20;36449 B16128.21;42441 B16128.22;45764 B16128.23;46282 B16128.24;42256 B16128.25;46484 B16128.26;46611 B16128.27;46703 B16128.28;43122 B16128.29;46873 B16128.30;46937 B16128.31;47025 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (288679) 16777216, degreeTerms% "13901 1;13904 -1;26268 -1;29437 -1;31842 -1;34222 -1;29983 -1;35971 -1;39838 -1;40224 -1;37181 -1;39621 -1;40061 -1;40705 -1;41538 -1;44485 -1;44613 -1;44691 -1;33718 -1;41329 -1;45235 -1;45496 -1;36449 -1;42441 -1;45764 -1;46282 -1;42256 -1;46484 -1;46611 -1;46703 -1;43122 -1;46873 -1;46937 -1;47025 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-208601) 33554432, degreeTerms% "13901 1;13903 -1;30328 -1;31543 -1;31916 -1;34463 -1;37181 -2;39621 -2;40061 -2;40705 -2;41538 -1;44485 -1;44613 -1;44691 -1;39896 -1;45626 -1;45776 -1;45897 -1;42256 -2;46484 -2;46611 -2;46703 -2;43122 -1;46873 -1;46937 -1;47025 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13903 B16128.33;30328 B16128.34;31543 B16128.35;31916 B16128.36;34463 B16128.37;37181 B16128.9;39621 B16128.10;40061 B16128.11;40705 B16128.12;37181 B16128.38;39621 B16128.39;40061 B16128.40;40705 B16128.41;41538 B16128.13;44485 B16128.14;44613 B16128.15;44691 B16128.16;39896 B16128.42;45626 B16128.43;45776 B16128.64;45897 B16128.45;42256 B16128.25;46484 B16128.26;46611 B16128.27;46703 B16128.28;42256 B16128.46;46484 B16128.47;46611 B16128.48;46703 B16128.49;43122 B16128.29;46873 B16128.30;46937 B16128.31;47025 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-683003) 67108864, degreeTerms% "13901 1;13902 -1;30982 -1;38397 -1;43951 -1;44968 -1;33718 -2;41329 -2;45235 -2;45496 -2;36449 -1;42441 -1;45764 -1;46282 -1;39896 -1;45626 -1;45776 -1;45897 -1;42256 -2;46484 -2;46611 -2;46703 -2;43122 -1;46873 -1;46937 -1;47025 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13902 B16128.33;30982 B16128.50;38397 B16128.51;43951 B16128.52;44968 B16128.53;33718 B16128.17;41329 B16128.18;45235 B16128.19;45496 B16128.20;33718 B16128.54;41329 B16128.55;45235 B16128.56;45496 B16128.57;36449 B16128.21;42441 B16128.22;45764 B16128.23;46282 B16128.24;39896 B16128.42;45626 B16128.43;45776 B16128.64;45897 B16128.45;42256 B16128.25;46484 B16128.26;46611 B16128.27;46703 B16128.28;42256 B16128.46;46484 B16128.47;46611 B16128.48;46703 B16128.49;43122 B16128.29;46873 B16128.30;46937 B16128.31;47025 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-570927) 67108864, degreeTerms% "13907 1;13913 -1;23090 -1;24028 -1;29439 -1;34223 -1;29443 -1;34224 -1;35979 -1;40225 -1;31547 -1;34464 -1;39622 -1;40706 -1;39623 -1;40707 -1;44486 -1;44692 -1;38420 -1;44988 -1;41295 -1;45508 -1;41341 -1;45511 -1;42429 -1;46293 -1;45633 -1;45899 -1;46487 -1;46708 -1;46488 -1;46709 -1;46876 -1;47026 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13913 B16128.33;23090 B16128.58;24028 B16128.59;29439 B16128.2;34223 B16128.4;29443 B16128.60;34224 B16128.61;35979 B16128.6;40225 B16128.8;31547 B16128.35;34464 B16128.37;39622 B16128.10;40706 B16128.12;39623 B16128.39;40707 B16128.41;44486 B16128.14;44692 B16128.16;38420 B16128.51;44988 B16128.53;41295 B16128.18;45508 B16128.20;41341 B16128.55;45511 B16128.57;42429 B16128.22;46293 B16128.24;45633 B16128.43;45899 B16128.45;46487 B16128.26;46708 B16128.28;46488 B16128.47;46709 B16128.49;46876 B16128.30;47026 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-171797) 33554432, degreeTerms% "13907 1;13912 -1;23334 -1;24028 -1;31778 -1;34223 -1;31789 -1;34224 -1;39830 -1;40225 -1;31901 -1;34464 -1;40009 -1;40706 -1;40021 -1;40707 -1;44604 -1;44692 -1;43937 -1;44988 -1;45201 -1;45508 -1;45242 -1;45511 -1;45753 -1;46293 -1;45778 -1;45899 -1;46613 -1;46708 -1;46614 -1;46709 -1;46938 -1;47026 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13912 B16128.33;23334 B16128.62;24028 B16128.59;31778 B16128.3;34223 B16128.4;31789 B16128.63;34224 B16128.61;39830 B16128.65;40225 B16128.8;31901 B16128.36;34464 B16128.37;40009 B16128.11;40706 B16128.12;40021 B16128.40;40707 B16128.41;44604 B16128.66;44692 B16128.16;43937 B16128.52;44988 B16128.53;45201 B16128.19;45508 B16128.20;45242 B16128.56;45511 B16128.57;45753 B16128.23;46293 B16128.24;45778 B16128.44;45899 B16128.45;46613 B16128.27;46708 B16128.28;46614 B16128.48;46709 B16128.49;46938 B16128.31;47026 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-302301) 67108864, degreeTerms% "13907 1;13911 -1;26242 -1;29439 -1;31778 -1;34223 -1;29968 -1;35979 -1;39830 -1;40225 -1;37153 -1;39622 -1;40009 -1;40706 -1;41526 -1;44486 -1;44604 -1;44692 -1;33703 -1;41295 -1;45201 -1;45508 -1;36446 -1;42429 -1;45753 -1;46293 -1;42249 -1;46487 -1;46613 -1;46708 -1;43118 -1;46876 -1;46938 -1;47026 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13911 B16128.33;26242 B16128.1;29439 B16128.2;31778 B16128.3;34223 B16128.4;29968 B16128.5;35979 B16128.6;39830 B16128.65;40225 B16128.8;37153 B16128.9;39622 B16128.10;40009 B16128.11;40706 B16128.12;41526 B16128.13;44486 B16128.14;44604 B16128.66;44692 B16128.16;33703 B16128.17;41295 B16128.18;45201 B16128.19;45508 B16128.20;36446 B16128.21;42429 B16128.22;45753 B16128.23;46293 B16128.24;42249 B16128.25;46487 B16128.26;46613 B16128.27;46708 B16128.28;43118 B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2885921) 67108864, degreeTerms% "13907 1;13910 -1;26273 -1;29443 -1;31789 -1;34224 -1;29968 -1;35979 -1;39830 -1;40225 -1;37182 -1;39623 -1;40021 -1;40707 -1;41526 -1;44486 -1;44604 -1;44692 -1;33738 -1;41341 -1;45242 -1;45511 -1;36446 -1;42429 -1;45753 -1;46293 -1;42271 -1;46488 -1;46614 -1;46709 -1;43118 -1;46876 -1;46938 -1;47026 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13910 B16128.33;26273 B16128.67;29443 B16128.60;31789 B16128.63;34224 B16128.61;29968 B16128.5;35979 B16128.6;39830 B16128.65;40225 B16128.8;37182 B16128.38;39623 B16128.39;40021 B16128.40;40707 B16128.41;41526 B16128.13;44486 B16128.14;44604 B16128.66;44692 B16128.16;33738 B16128.54;41341 B16128.55;45242 B16128.56;45511 B16128.57;36446 B16128.21;42429 B16128.22;45753 B16128.23;46293 B16128.24;42271 B16128.46;46488 B16128.47;46614 B16128.48;46709 B16128.49;43118 B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-81783) 16777216, degreeTerms% "13907 1;13909 -1;30329 -1;31547 -1;31901 -1;34464 -1;37153 -1;39622 -1;40009 -1;40706 -1;37182 -1;39623 -1;40021 -1;40707 -1;41526 -1;44486 -1;44604 -1;44692 -1;39929 -1;45633 -1;45778 -1;45899 -1;42249 -1;46487 -1;46613 -1;46708 -1;42271 -1;46488 -1;46614 -1;46709 -1;43118 -1;46876 -1;46938 -1;47026 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13909 B16128.33;30329 B16128.34;31547 B16128.35;31901 B16128.36;34464 B16128.37;37153 B16128.9;39622 B16128.10;40009 B16128.11;40706 B16128.12;37182 B16128.38;39623 B16128.39;40021 B16128.40;40707 B16128.41;41526 B16128.13;44486 B16128.14;44604 B16128.66;44692 B16128.16;39929 B16128.42;45633 B16128.43;45778 B16128.44;45899 B16128.45;42249 B16128.25;46487 B16128.26;46613 B16128.27;46708 B16128.28;42271 B16128.46;46488 B16128.47;46614 B16128.48;46709 B16128.49;43118 B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2144409) 67108864, degreeTerms% "13907 1;13908 -1;31015 -1;38420 -1;43937 -1;44988 -1;33703 -1;41295 -1;45201 -1;45508 -1;33738 -1;41341 -1;45242 -1;45511 -1;36446 -1;42429 -1;45753 -1;46293 -1;39929 -1;45633 -1;45778 -1;45899 -1;42249 -1;46487 -1;46613 -1;46708 -1;42271 -1;46488 -1;46614 -1;46709 -1;43118 -1;46876 -1;46938 -1;47026 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13908 B16128.33;31015 B16128.50;38420 B16128.51;43937 B16128.52;44988 B16128.53;33703 B16128.17;41295 B16128.18;45201 B16128.19;45508 B16128.20;33738 B16128.54;41341 B16128.55;45242 B16128.56;45511 B16128.57;36446 B16128.21;42429 B16128.22;45753 B16128.23;46293 B16128.24;39929 B16128.42;45633 B16128.43;45778 B16128.44;45899 B16128.45;42249 B16128.25;46487 B16128.26;46613 B16128.27;46708 B16128.28;42271 B16128.46;46488 B16128.47;46614 B16128.48;46709 B16128.49;43118 B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-13015) 2097152, degreeTerms% "13914 1;13919 -1;23091 -1;24029 -1;29444 -2;34226 -2;35982 -1;40227 -1;31548 -1;34466 -1;39624 -2;40708 -2;44487 -1;44693 -1;38417 -1;44987 -1;41343 -2;45514 -2;42450 -1;46297 -1;45631 -1;45900 -1;46489 -2;46710 -2;46877 -1;47027 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13919 B16128.33;23091 B16128.58;24029 B16128.59;29444 B16128.2;34226 B16128.4;29444 B16128.60;34226 B16128.61;35982 B16128.6;40227 B16128.8;31548 B16128.35;34466 B16128.37;39624 B16128.10;40708 B16128.12;39624 B16128.39;40708 B16128.41;44487 B16128.14;44693 B16128.16;38417 B16128.51;44987 B16128.53;41343 B16128.18;45514 B16128.20;41343 B16128.55;45514 B16128.57;42450 B16128.22;46297 B16128.24;45631 B16128.43;45900 B16128.45;46489 B16128.26;46710 B16128.28;46489 B16128.47;46710 B16128.49;46877 B16128.30;47027 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-628039) 33554432, degreeTerms% "13914 1;13918 -1;23342 -1;24029 -1;31799 -2;34226 -2;39840 -1;40227 -1;31908 -1;34466 -1;40042 -2;40708 -2;44615 -1;44693 -1;43927 -1;44987 -1;45244 -2;45514 -2;45768 -1;46297 -1;45777 -1;45900 -1;46615 -2;46710 -2;46939 -1;47027 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13918 B16128.33;23342 B16128.62;24029 B16128.59;31799 B16128.3;34226 B16128.4;31799 B16128.63;34226 B16128.61;39840 B16128.7;40227 B16128.8;31908 B16128.68;34466 B16128.37;40042 B16128.11;40708 B16128.12;40042 B16128.40;40708 B16128.41;44615 B16128.15;44693 B16128.16;43927 B16128.52;44987 B16128.53;45244 B16128.19;45514 B16128.20;45244 B16128.56;45514 B16128.57;45768 B16128.23;46297 B16128.24;45777 B16128.44;45900 B16128.45;46615 B16128.27;46710 B16128.28;46615 B16128.48;46710 B16128.49;46939 B16128.31;47027 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-260071) 33554432, degreeTerms% "13914 1;13917 -1;26275 -1;29444 -1;31799 -1;34226 -1;29986 -1;35982 -1;39840 -1;40227 -1;37183 -1;39624 -1;40042 -1;40708 -1;41539 -1;44487 -1;44615 -1;44693 -1;33724 -1;41343 -1;45244 -1;45514 -1;36452 -1;42450 -1;45768 -1;46297 -1;42261 -1;46489 -1;46615 -1;46710 -1;43125 -1;46877 -1;46939 -1;47027 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13917 B16128.0;26275 B16128.1;29444 B16128.2;31799 B16128.3;34226 B16128.4;29986 B16128.5;35982 B16128.6;39840 B16128.7;40227 B16128.8;37183 B16128.9;39624 B16128.10;40042 B16128.11;40708 B16128.12;41539 B16128.13;44487 B16128.14;44615 B16128.15;44693 B16128.16;33724 B16128.17;41343 B16128.18;45244 B16128.19;45514 B16128.20;36452 B16128.21;42450 B16128.22;45768 B16128.23;46297 B16128.24;42261 B16128.25;46489 B16128.26;46615 B16128.27;46710 B16128.28;43125 B16128.29;46877 B16128.30;46939 B16128.31;47027 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-260071) 33554432, degreeTerms% "13914 1;13917 -1;26275 -1;29444 -1;31799 -1;34226 -1;29986 -1;35982 -1;39840 -1;40227 -1;37183 -1;39624 -1;40042 -1;40708 -1;41539 -1;44487 -1;44615 -1;44693 -1;33724 -1;41343 -1;45244 -1;45514 -1;36452 -1;42450 -1;45768 -1;46297 -1;42261 -1;46489 -1;46615 -1;46710 -1;43125 -1;46877 -1;46939 -1;47027 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-756649) 67108864, degreeTerms% "13914 1;13916 -1;30330 -1;31548 -1;31908 -1;34466 -1;37183 -2;39624 -2;40042 -2;40708 -2;41539 -1;44487 -1;44615 -1;44693 -1;39904 -1;45631 -1;45777 -1;45900 -1;42261 -2;46489 -2;46615 -2;46710 -2;43125 -1;46877 -1;46939 -1;47027 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13916 B16128.33;30330 B16128.34;31548 B16128.35;31908 B16128.68;34466 B16128.37;37183 B16128.9;39624 B16128.10;40042 B16128.11;40708 B16128.12;37183 B16128.38;39624 B16128.39;40042 B16128.40;40708 B16128.41;41539 B16128.13;44487 B16128.14;44615 B16128.15;44693 B16128.16;39904 B16128.42;45631 B16128.43;45777 B16128.44;45900 B16128.45;42261 B16128.25;46489 B16128.26;46615 B16128.27;46710 B16128.28;42261 B16128.46;46489 B16128.47;46615 B16128.48;46710 B16128.49;43125 B16128.29;46877 B16128.30;46939 B16128.31;47027 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-825345) 67108864, degreeTerms% "13914 1;13915 -1;30989 -1;38417 -1;43927 -1;44987 -1;33724 -2;41343 -2;45244 -2;45514 -2;36452 -1;42450 -1;45768 -1;46297 -1;39904 -1;45631 -1;45777 -1;45900 -1;42261 -2;46489 -2;46615 -2;46710 -2;43125 -1;46877 -1;46939 -1;47027 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13915 B16128.33;30989 B16128.50;38417 B16128.51;43927 B16128.52;44987 B16128.53;33724 B16128.17;41343 B16128.18;45244 B16128.19;45514 B16128.20;33724 B16128.54;41343 B16128.55;45244 B16128.56;45514 B16128.57;36452 B16128.21;42450 B16128.22;45768 B16128.23;46297 B16128.24;39904 B16128.42;45631 B16128.43;45777 B16128.44;45900 B16128.45;42261 B16128.25;46489 B16128.26;46615 B16128.27;46710 B16128.28;42261 B16128.46;46489 B16128.47;46615 B16128.48;46710 B16128.49;43125 B16128.29;46877 B16128.30;46939 B16128.31;47027 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (47989) 16777216, degreeTerms% "13920 1;13925 -1;23092 -1;24030 -1;29440 -2;34227 -2;35978 -1;40228 -1;31549 -1;34469 -1;39626 -2;40710 -2;44488 -1;44694 -1;38419 -1;44990 -1;41284 -2;45507 -2;42396 -1;46291 -1;45634 -1;45904 -1;46463 -2;46711 -2;46863 -1;47028 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13925 B16128.33;23092 B16128.58;24030 B16128.59;29440 B16128.2;34227 B16128.4;29440 B16128.60;34227 B16128.61;35978 B16128.6;40228 B16128.8;31549 B16128.35;34469 B16128.37;39626 B16128.10;40710 B16128.12;39626 B16128.39;40710 B16128.41;44488 B16128.14;44694 B16128.16;38419 B16128.51;44990 B16128.53;41284 B16128.18;45507 B16128.20;41284 B16128.55;45507 B16128.57;42396 B16128.22;46291 B16128.24;45634 B16128.43;45904 B16128.45;46463 B16128.69;46711 B16128.28;46463 B16128.70;46711 B16128.49;46863 B16128.71;47028 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-556325) 67108864, degreeTerms% "13920 1;13924 -1;23361 -1;24030 -1;31823 -2;34227 -2;39841 -1;40228 -1;31917 -1;34469 -1;40063 -2;40710 -2;44616 -1;44694 -1;43966 -1;44990 -1;45190 -2;45507 -2;45733 -1;46291 -1;45780 -1;45904 -1;46620 -2;46711 -2;46940 -1;47028 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13924 B16128.33;23361 B16128.62;24030 B16128.59;31823 B16128.3;34227 B16128.4;31823 B16128.63;34227 B16128.61;39841 B16128.7;40228 B16128.8;31917 B16128.36;34469 B16128.37;40063 B16128.11;40710 B16128.12;40063 B16128.40;40710 B16128.41;44616 B16128.15;44694 B16128.16;43966 B16128.52;44990 B16128.53;45190 B16128.19;45507 B16128.20;45190 B16128.56;45507 B16128.57;45733 B16128.23;46291 B16128.24;45780 B16128.44;45904 B16128.45;46620 B16128.27;46711 B16128.28;46620 B16128.48;46711 B16128.49;46940 B16128.31;47028 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-102079) 67108864, degreeTerms% "13920 1;13923 -1;26233 -1;29440 -1;31823 -1;34227 -1;29948 -1;35978 -1;39841 -1;40228 -1;37162 -1;39626 -1;40063 -1;40710 -1;41496 -1;44488 -1;44616 -1;44694 -1;33673 -1;41284 -1;45190 -1;45507 -1;36422 -1;42396 -1;45733 -1;46291 -1;42234 -1;46463 -1;46620 -1;46711 -1;43093 -1;46863 -1;46940 -1;47028 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13923 B16128.0;26233 B16128.1;29440 B16128.2;31823 B16128.3;34227 B16128.4;29948 B16128.5;35978 B16128.6;39841 B16128.7;40228 B16128.8;37162 B16128.9;39626 B16128.10;40063 B16128.11;40710 B16128.12;41496 B16128.13;44488 B16128.14;44616 B16128.15;44694 B16128.16;33673 B16128.17;41284 B16128.18;45190 B16128.19;45507 B16128.20;36422 B16128.21;42396 B16128.22;45733 B16128.23;46291 B16128.24;42234 B16128.72;46463 B16128.69;46620 B16128.27;46711 B16128.28;43093 B16128.29;46863 B16128.71;46940 B16128.31;47028 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-102079) 67108864, degreeTerms% "13920 1;13923 -1;26233 -1;29440 -1;31823 -1;34227 -1;29948 -1;35978 -1;39841 -1;40228 -1;37162 -1;39626 -1;40063 -1;40710 -1;41496 -1;44488 -1;44616 -1;44694 -1;33673 -1;41284 -1;45190 -1;45507 -1;36422 -1;42396 -1;45733 -1;46291 -1;42234 -1;46463 -1;46620 -1;46711 -1;43093 -1;46863 -1;46940 -1;47028 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-37929) 4194304, degreeTerms% "13920 1;13922 -1;30331 -1;31549 -1;31917 -1;34469 -1;37162 -2;39626 -2;40063 -2;40710 -2;41496 -1;44488 -1;44616 -1;44694 -1;39927 -1;45634 -1;45780 -1;45904 -1;42234 -2;46463 -2;46620 -2;46711 -2;43093 -1;46863 -1;46940 -1;47028 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13922 B16128.33;30331 B16128.34;31549 B16128.35;31917 B16128.36;34469 B16128.37;37162 B16128.9;39626 B16128.10;40063 B16128.11;40710 B16128.12;37162 B16128.38;39626 B16128.39;40063 B16128.40;40710 B16128.41;41496 B16128.13;44488 B16128.14;44616 B16128.15;44694 B16128.16;39927 B16128.42;45634 B16128.43;45780 B16128.44;45904 B16128.45;42234 B16128.72;46463 B16128.69;46620 B16128.27;46711 B16128.28;42234 B16128.73;46463 B16128.70;46620 B16128.48;46711 B16128.49;43093 B16128.29;46863 B16128.71;46940 B16128.31;47028 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (196821) 67108864, degreeTerms% "13920 1;13921 -1;31000 -1;38419 -1;43966 -1;44990 -1;33673 -2;41284 -2;45190 -2;45507 -2;36422 -1;42396 -1;45733 -1;46291 -1;39927 -1;45634 -1;45780 -1;45904 -1;42234 -2;46463 -2;46620 -2;46711 -2;43093 -1;46863 -1;46940 -1;47028 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13921 B16128.33;31000 B16128.50;38419 B16128.51;43966 B16128.52;44990 B16128.53;33673 B16128.17;41284 B16128.18;45190 B16128.19;45507 B16128.20;33673 B16128.54;41284 B16128.55;45190 B16128.56;45507 B16128.57;36422 B16128.21;42396 B16128.22;45733 B16128.23;46291 B16128.24;39927 B16128.42;45634 B16128.43;45780 B16128.44;45904 B16128.45;42234 B16128.72;46463 B16128.69;46620 B16128.27;46711 B16128.28;42234 B16128.73;46463 B16128.70;46620 B16128.48;46711 B16128.49;43093 B16128.29;46863 B16128.71;46940 B16128.31;47028 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-238347) 16777216, degreeTerms% "13926 1;13932 -1;23093 -1;24031 -1;29441 -1;34228 -1;29445 -1;34230 -1;35980 -1;40230 -1;31545 -1;34467 -1;39625 -1;40709 -1;39628 -1;40711 -1;44489 -1;44695 -1;38421 -1;44991 -1;41314 -1;45510 -1;41342 -1;45512 -1;42436 -1;46294 -1;45629 -1;45903 -1;46490 -1;46712 -1;46491 -1;46713 -1;46878 -1;47029 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13932 B16128.33;23093 B16128.58;24031 B16128.59;29441 B16128.2;34228 B16128.4;29445 B16128.60;34230 B16128.61;35980 B16128.6;40230 B16128.8;31545 B16128.35;34467 B16128.37;39625 B16128.10;40709 B16128.12;39628 B16128.39;40711 B16128.41;44489 B16128.14;44695 B16128.16;38421 B16128.51;44991 B16128.53;41314 B16128.18;45510 B16128.20;41342 B16128.55;45512 B16128.57;42436 B16128.22;46294 B16128.24;45629 B16128.43;45903 B16128.45;46490 B16128.69;46712 B16128.28;46491 B16128.47;46713 B16128.49;46878 B16128.71;47029 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-932781) 67108864, degreeTerms% "13926 1;13931 -1;23362 -1;24031 -1;31829 -1;34228 -1;31843 -1;34230 -1;39843 -1;40230 -1;31915 -1;34467 -1;40062 -1;40709 -1;40065 -1;40711 -1;44618 -1;44695 -1;43967 -1;44991 -1;45220 -1;45510 -1;45243 -1;45512 -1;45760 -1;46294 -1;45775 -1;45903 -1;46619 -1;46712 -1;46621 -1;46713 -1;46941 -1;47029 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13931 B16128.33;23362 B16128.62;24031 B16128.59;31829 B16128.3;34228 B16128.4;31843 B16128.63;34230 B16128.61;39843 B16128.7;40230 B16128.8;31915 B16128.68;34467 B16128.37;40062 B16128.11;40709 B16128.12;40065 B16128.40;40711 B16128.41;44618 B16128.15;44695 B16128.16;43967 B16128.52;44991 B16128.53;45220 B16128.19;45510 B16128.20;45243 B16128.56;45512 B16128.57;45760 B16128.23;46294 B16128.24;45775 B16128.44;45903 B16128.45;46619 B16128.27;46712 B16128.28;46621 B16128.48;46713 B16128.49;46941 B16128.31;47029 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-182021) 16777216, degreeTerms% "13926 1;13930 -1;26250 -1;29441 -1;31829 -1;34228 -1;29975 -1;35980 -1;39843 -1;40230 -1;37132 -1;39625 -1;40062 -1;40709 -1;41508 -1;44489 -1;44618 -1;44695 -1;33694 -1;41314 -1;45220 -1;45510 -1;36438 -1;42436 -1;45760 -1;46294 -1;42232 -1;46490 -1;46619 -1;46712 -1;43102 -1;46878 -1;46941 -1;47029 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13930 B16128.33;26250 B16128.1;29441 B16128.2;31829 B16128.3;34228 B16128.4;29975 B16128.5;35980 B16128.6;39843 B16128.7;40230 B16128.8;37132 B16128.9;39625 B16128.10;40062 B16128.11;40709 B16128.12;41508 B16128.13;44489 B16128.14;44618 B16128.15;44695 B16128.16;33694 B16128.17;41314 B16128.18;45220 B16128.19;45510 B16128.20;36438 B16128.21;42436 B16128.22;45760 B16128.23;46294 B16128.24;42232 B16128.25;46490 B16128.69;46619 B16128.27;46712 B16128.28;43102 B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-253973) 16777216, degreeTerms% "13926 1;13929 -1;26274 -1;29445 -1;31843 -1;34230 -1;29975 -1;35980 -1;39843 -1;40230 -1;37178 -1;39628 -1;40065 -1;40711 -1;41508 -1;44489 -1;44618 -1;44695 -1;33736 -1;41342 -1;45243 -1;45512 -1;36438 -1;42436 -1;45760 -1;46294 -1;42266 -1;46491 -1;46621 -1;46713 -1;43102 -1;46878 -1;46941 -1;47029 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13929 B16128.33;26274 B16128.67;29445 B16128.60;31843 B16128.63;34230 B16128.61;29975 B16128.5;35980 B16128.6;39843 B16128.7;40230 B16128.8;37178 B16128.38;39628 B16128.39;40065 B16128.40;40711 B16128.41;41508 B16128.13;44489 B16128.14;44618 B16128.15;44695 B16128.16;33736 B16128.54;41342 B16128.55;45243 B16128.56;45512 B16128.57;36438 B16128.21;42436 B16128.22;45760 B16128.23;46294 B16128.24;42266 B16128.46;46491 B16128.47;46621 B16128.48;46713 B16128.49;43102 B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-328075) 67108864, degreeTerms% "13926 1;13928 -1;30325 -1;31545 -1;31915 -1;34467 -1;37132 -1;39625 -1;40062 -1;40709 -1;37178 -1;39628 -1;40065 -1;40711 -1;41508 -1;44489 -1;44618 -1;44695 -1;39918 -1;45629 -1;45775 -1;45903 -1;42232 -1;46490 -1;46619 -1;46712 -1;42266 -1;46491 -1;46621 -1;46713 -1;43102 -1;46878 -1;46941 -1;47029 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13928 B16128.33;30325 B16128.34;31545 B16128.35;31915 B16128.68;34467 B16128.37;37132 B16128.9;39625 B16128.10;40062 B16128.11;40709 B16128.12;37178 B16128.38;39628 B16128.39;40065 B16128.40;40711 B16128.41;41508 B16128.13;44489 B16128.14;44618 B16128.15;44695 B16128.16;39918 B16128.42;45629 B16128.43;45775 B16128.44;45903 B16128.45;42232 B16128.25;46490 B16128.69;46619 B16128.27;46712 B16128.28;42266 B16128.46;46491 B16128.47;46621 B16128.48;46713 B16128.49;43102 B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1181345) 67108864, degreeTerms% "13926 1;13927 -1;31012 -1;38421 -1;43967 -1;44991 -1;33694 -1;41314 -1;45220 -1;45510 -1;33736 -1;41342 -1;45243 -1;45512 -1;36438 -1;42436 -1;45760 -1;46294 -1;39918 -1;45629 -1;45775 -1;45903 -1;42232 -1;46490 -1;46619 -1;46712 -1;42266 -1;46491 -1;46621 -1;46713 -1;43102 -1;46878 -1;46941 -1;47029 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13927 B16128.33;31012 B16128.50;38421 B16128.51;43967 B16128.52;44991 B16128.53;33694 B16128.17;41314 B16128.18;45220 B16128.19;45510 B16128.20;33736 B16128.54;41342 B16128.55;45243 B16128.56;45512 B16128.57;36438 B16128.21;42436 B16128.22;45760 B16128.23;46294 B16128.24;39918 B16128.42;45629 B16128.43;45775 B16128.44;45903 B16128.45;42232 B16128.25;46490 B16128.69;46619 B16128.27;46712 B16128.28;42266 B16128.46;46491 B16128.47;46621 B16128.48;46713 B16128.49;43102 B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1727717) 67108864, degreeTerms% "13933 1;13938 -1;23094 -1;24032 -1;29446 -2;34241 -2;35970 -1;40231 -1;31561 -1;34490 -1;39651 -2;40724 -2;44492 -1;44696 -1;38395 -1;44966 -1;41327 -2;45495 -2;42439 -1;46281 -1;45635 -1;45917 -1;46492 -2;46714 -2;46879 -1;47030 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13938 B16128.33;23094 B16128.58;24032 B16128.59;29446 B16128.2;34241 B16128.4;29446 B16128.60;34241 B16128.61;35970 B16128.6;40231 B16128.8;31561 B16128.35;34490 B16128.37;39651 B16128.10;40724 B16128.12;39651 B16128.39;40724 B16128.41;44492 B16128.14;44696 B16128.16;38395 B16128.51;44966 B16128.53;41327 B16128.18;45495 B16128.20;41327 B16128.55;45495 B16128.57;42439 B16128.22;46281 B16128.24;45635 B16128.43;45917 B16128.45;46492 B16128.26;46714 B16128.28;46492 B16128.47;46714 B16128.49;46879 B16128.30;47030 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2098387) 67108864, degreeTerms% "13933 1;13937 -1;23363 -1;24032 -1;31844 -2;34241 -2;39844 -1;40231 -1;31925 -1;34490 -1;40074 -2;40724 -2;44620 -1;44696 -1;43948 -1;44966 -1;45234 -2;45495 -2;45763 -1;46281 -1;45793 -1;45917 -1;46622 -2;46714 -2;46942 -1;47030 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13937 B16128.33;23363 B16128.62;24032 B16128.59;31844 B16128.3;34241 B16128.4;31844 B16128.63;34241 B16128.61;39844 B16128.7;40231 B16128.8;31925 B16128.36;34490 B16128.37;40074 B16128.11;40724 B16128.12;40074 B16128.40;40724 B16128.41;44620 B16128.15;44696 B16128.16;43948 B16128.52;44966 B16128.53;45234 B16128.19;45495 B16128.20;45234 B16128.56;45495 B16128.57;45763 B16128.23;46281 B16128.24;45793 B16128.64;45917 B16128.45;46622 B16128.27;46714 B16128.28;46622 B16128.48;46714 B16128.49;46942 B16128.31;47030 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-986345) 33554432, degreeTerms% "13933 1;13936 -1;26267 -1;29446 -1;31844 -1;34241 -1;29982 -1;35970 -1;39844 -1;40231 -1;37199 -1;39651 -1;40074 -1;40724 -1;41543 -1;44492 -1;44620 -1;44696 -1;33712 -1;41327 -1;45234 -1;45495 -1;36447 -1;42439 -1;45763 -1;46281 -1;42253 -1;46492 -1;46622 -1;46714 -1;43119 -1;46879 -1;46942 -1;47030 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13936 B16128.0;26267 B16128.1;29446 B16128.2;31844 B16128.3;34241 B16128.4;29982 B16128.5;35970 B16128.6;39844 B16128.7;40231 B16128.8;37199 B16128.9;39651 B16128.10;40074 B16128.11;40724 B16128.12;41543 B16128.13;44492 B16128.14;44620 B16128.15;44696 B16128.16;33712 B16128.17;41327 B16128.18;45234 B16128.19;45495 B16128.20;36447 B16128.21;42439 B16128.22;45763 B16128.23;46281 B16128.24;42253 B16128.72;46492 B16128.26;46622 B16128.27;46714 B16128.28;43119 B16128.29;46879 B16128.30;46942 B16128.31;47030 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-986345) 33554432, degreeTerms% "13933 1;13936 -1;26267 -1;29446 -1;31844 -1;34241 -1;29982 -1;35970 -1;39844 -1;40231 -1;37199 -1;39651 -1;40074 -1;40724 -1;41543 -1;44492 -1;44620 -1;44696 -1;33712 -1;41327 -1;45234 -1;45495 -1;36447 -1;42439 -1;45763 -1;46281 -1;42253 -1;46492 -1;46622 -1;46714 -1;43119 -1;46879 -1;46942 -1;47030 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-834507) 33554432, degreeTerms% "13933 1;13935 -1;30355 -1;31561 -1;31925 -1;34490 -1;37199 -2;39651 -2;40074 -2;40724 -2;41543 -1;44492 -1;44620 -1;44696 -1;39892 -1;45635 -1;45793 -1;45917 -1;42253 -2;46492 -2;46622 -2;46714 -2;43119 -1;46879 -1;46942 -1;47030 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13935 B16128.33;30355 B16128.34;31561 B16128.35;31925 B16128.36;34490 B16128.37;37199 B16128.9;39651 B16128.10;40074 B16128.11;40724 B16128.12;37199 B16128.38;39651 B16128.39;40074 B16128.40;40724 B16128.41;41543 B16128.13;44492 B16128.14;44620 B16128.15;44696 B16128.16;39892 B16128.42;45635 B16128.43;45793 B16128.64;45917 B16128.45;42253 B16128.72;46492 B16128.26;46622 B16128.27;46714 B16128.28;42253 B16128.73;46492 B16128.47;46622 B16128.48;46714 B16128.49;43119 B16128.29;46879 B16128.30;46942 B16128.31;47030 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-177033) 16777216, degreeTerms% "13933 1;13934 -1;30975 -1;38395 -1;43948 -1;44966 -1;33712 -2;41327 -2;45234 -2;45495 -2;36447 -1;42439 -1;45763 -1;46281 -1;39892 -1;45635 -1;45793 -1;45917 -1;42253 -2;46492 -2;46622 -2;46714 -2;43119 -1;46879 -1;46942 -1;47030 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13934 B16128.33;30975 B16128.50;38395 B16128.51;43948 B16128.52;44966 B16128.53;33712 B16128.17;41327 B16128.18;45234 B16128.19;45495 B16128.20;33712 B16128.54;41327 B16128.55;45234 B16128.56;45495 B16128.57;36447 B16128.21;42439 B16128.22;45763 B16128.23;46281 B16128.24;39892 B16128.42;45635 B16128.43;45793 B16128.64;45917 B16128.45;42253 B16128.72;46492 B16128.26;46622 B16128.27;46714 B16128.28;42253 B16128.73;46492 B16128.47;46622 B16128.48;46714 B16128.49;43119 B16128.29;46879 B16128.30;46942 B16128.31;47030 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-676537) 33554432, degreeTerms% "13939 1;13945 -1;23096 -1;24034 -1;29448 -1;34242 -1;29452 -1;34243 -1;35973 -1;40232 -1;31565 -1;34491 -1;39652 -1;40725 -1;39653 -1;40726 -1;44493 -1;44697 -1;38402 -1;44971 -1;41293 -1;45498 -1;41330 -1;45501 -1;42427 -1;46285 -1;45642 -1;45919 -1;46495 -1;46719 -1;46496 -1;46720 -1;46881 -1;47031 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13945 B16128.33;23096 B16128.58;24034 B16128.59;29448 B16128.2;34242 B16128.4;29452 B16128.60;34243 B16128.61;35973 B16128.6;40232 B16128.8;31565 B16128.35;34491 B16128.37;39652 B16128.10;40725 B16128.12;39653 B16128.39;40726 B16128.41;44493 B16128.14;44697 B16128.16;38402 B16128.51;44971 B16128.53;41293 B16128.18;45498 B16128.20;41330 B16128.55;45501 B16128.57;42427 B16128.22;46285 B16128.24;45642 B16128.43;45919 B16128.45;46495 B16128.69;46719 B16128.28;46496 B16128.47;46720 B16128.49;46881 B16128.71;47031 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-985715) 67108864, degreeTerms% "13939 1;13944 -1;23335 -1;24034 -1;31779 -1;34242 -1;31790 -1;34243 -1;39831 -1;40232 -1;31904 -1;34491 -1;40011 -1;40725 -1;40023 -1;40726 -1;44605 -1;44697 -1;43933 -1;44971 -1;45200 -1;45498 -1;45236 -1;45501 -1;45752 -1;46285 -1;45795 -1;45919 -1;46624 -1;46719 -1;46625 -1;46720 -1;46943 -1;47031 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13944 B16128.33;23335 B16128.62;24034 B16128.59;31779 B16128.3;34242 B16128.4;31790 B16128.63;34243 B16128.61;39831 B16128.65;40232 B16128.8;31904 B16128.36;34491 B16128.37;40011 B16128.11;40725 B16128.12;40023 B16128.40;40726 B16128.41;44605 B16128.66;44697 B16128.16;43933 B16128.52;44971 B16128.53;45200 B16128.19;45498 B16128.20;45236 B16128.56;45501 B16128.57;45752 B16128.23;46285 B16128.24;45795 B16128.64;45919 B16128.45;46624 B16128.27;46719 B16128.28;46625 B16128.48;46720 B16128.49;46943 B16128.31;47031 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-313791) 33554432, degreeTerms% "13939 1;13943 -1;26241 -1;29448 -1;31779 -1;34242 -1;29967 -1;35973 -1;39831 -1;40232 -1;37157 -1;39652 -1;40011 -1;40725 -1;41528 -1;44493 -1;44605 -1;44697 -1;33697 -1;41293 -1;45200 -1;45498 -1;36443 -1;42427 -1;45752 -1;46285 -1;42245 -1;46495 -1;46624 -1;46719 -1;43116 -1;46881 -1;46943 -1;47031 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13943 B16128.33;26241 B16128.1;29448 B16128.2;31779 B16128.3;34242 B16128.4;29967 B16128.5;35973 B16128.6;39831 B16128.65;40232 B16128.8;37157 B16128.9;39652 B16128.10;40011 B16128.11;40725 B16128.12;41528 B16128.13;44493 B16128.14;44605 B16128.66;44697 B16128.16;33697 B16128.17;41293 B16128.18;45200 B16128.19;45498 B16128.20;36443 B16128.21;42427 B16128.22;45752 B16128.23;46285 B16128.24;42245 B16128.25;46495 B16128.69;46624 B16128.27;46719 B16128.28;43116 B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-700617) 67108864, degreeTerms% "13939 1;13942 -1;26269 -1;29452 -1;31790 -1;34243 -1;29967 -1;35973 -1;39831 -1;40232 -1;37200 -1;39653 -1;40023 -1;40726 -1;41528 -1;44493 -1;44605 -1;44697 -1;33717 -1;41330 -1;45236 -1;45501 -1;36443 -1;42427 -1;45752 -1;46285 -1;42257 -1;46496 -1;46625 -1;46720 -1;43116 -1;46881 -1;46943 -1;47031 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13942 B16128.33;26269 B16128.67;29452 B16128.60;31790 B16128.63;34243 B16128.61;29967 B16128.5;35973 B16128.6;39831 B16128.65;40232 B16128.8;37200 B16128.38;39653 B16128.39;40023 B16128.40;40726 B16128.41;41528 B16128.13;44493 B16128.14;44605 B16128.66;44697 B16128.16;33717 B16128.54;41330 B16128.55;45236 B16128.56;45501 B16128.57;36443 B16128.21;42427 B16128.22;45752 B16128.23;46285 B16128.24;42257 B16128.73;46496 B16128.47;46625 B16128.48;46720 B16128.49;43116 B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-289439) 33554432, degreeTerms% "13939 1;13941 -1;30356 -1;31565 -1;31904 -1;34491 -1;37157 -1;39652 -1;40011 -1;40725 -1;37200 -1;39653 -1;40023 -1;40726 -1;41528 -1;44493 -1;44605 -1;44697 -1;39900 -1;45642 -1;45795 -1;45919 -1;42245 -1;46495 -1;46624 -1;46719 -1;42257 -1;46496 -1;46625 -1;46720 -1;43116 -1;46881 -1;46943 -1;47031 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13941 B16128.33;30356 B16128.34;31565 B16128.35;31904 B16128.36;34491 B16128.37;37157 B16128.9;39652 B16128.10;40011 B16128.11;40725 B16128.12;37200 B16128.38;39653 B16128.39;40023 B16128.40;40726 B16128.41;41528 B16128.13;44493 B16128.14;44605 B16128.66;44697 B16128.16;39900 B16128.42;45642 B16128.43;45795 B16128.64;45919 B16128.45;42245 B16128.25;46495 B16128.69;46624 B16128.27;46719 B16128.28;42257 B16128.73;46496 B16128.47;46625 B16128.48;46720 B16128.49;43116 B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-644469) 67108864, degreeTerms% "13939 1;13940 -1;30981 -1;38402 -1;43933 -1;44971 -1;33697 -1;41293 -1;45200 -1;45498 -1;33717 -1;41330 -1;45236 -1;45501 -1;36443 -1;42427 -1;45752 -1;46285 -1;39900 -1;45642 -1;45795 -1;45919 -1;42245 -1;46495 -1;46624 -1;46719 -1;42257 -1;46496 -1;46625 -1;46720 -1;43116 -1;46881 -1;46943 -1;47031 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13940 B16128.33;30981 B16128.50;38402 B16128.51;43933 B16128.52;44971 B16128.53;33697 B16128.17;41293 B16128.18;45200 B16128.19;45498 B16128.20;33717 B16128.54;41330 B16128.55;45236 B16128.56;45501 B16128.57;36443 B16128.21;42427 B16128.22;45752 B16128.23;46285 B16128.24;39900 B16128.42;45642 B16128.43;45795 B16128.64;45919 B16128.45;42245 B16128.25;46495 B16128.69;46624 B16128.27;46719 B16128.28;42257 B16128.73;46496 B16128.47;46625 B16128.48;46720 B16128.49;43116 B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2207229) 67108864, degreeTerms% "13946 1;13951 -1;23097 -1;24035 -1;29453 -2;34245 -2;35975 -1;40234 -1;31566 -1;34493 -1;39654 -2;40727 -2;44494 -1;44698 -1;38399 -1;44970 -1;41332 -2;45504 -2;42443 -1;46289 -1;45640 -1;45920 -1;46497 -2;46721 -2;46882 -1;47032 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13951 B16128.33;23097 B16128.58;24035 B16128.59;29453 B16128.2;34245 B16128.4;29453 B16128.60;34245 B16128.61;35975 B16128.6;40234 B16128.8;31566 B16128.35;34493 B16128.37;39654 B16128.10;40727 B16128.12;39654 B16128.39;40727 B16128.41;44494 B16128.14;44698 B16128.16;38399 B16128.51;44970 B16128.53;41332 B16128.18;45504 B16128.20;41332 B16128.55;45504 B16128.57;42443 B16128.22;46289 B16128.24;45640 B16128.43;45920 B16128.45;46497 B16128.26;46721 B16128.28;46497 B16128.47;46721 B16128.49;46882 B16128.30;47032 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-249399) 33554432, degreeTerms% "13946 1;13950 -1;23343 -1;24035 -1;31800 -2;34245 -2;39845 -1;40234 -1;31912 -1;34493 -1;40044 -2;40727 -2;44621 -1;44698 -1;43924 -1;44970 -1;45238 -2;45504 -2;45765 -1;46289 -1;45796 -1;45920 -1;46626 -2;46721 -2;46944 -1;47032 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13950 B16128.33;23343 B16128.62;24035 B16128.59;31800 B16128.3;34245 B16128.4;31800 B16128.63;34245 B16128.61;39845 B16128.7;40234 B16128.8;31912 B16128.68;34493 B16128.37;40044 B16128.11;40727 B16128.12;40044 B16128.40;40727 B16128.41;44621 B16128.15;44698 B16128.16;43924 B16128.52;44970 B16128.53;45238 B16128.19;45504 B16128.20;45238 B16128.56;45504 B16128.57;45765 B16128.23;46289 B16128.24;45796 B16128.64;45920 B16128.45;46626 B16128.27;46721 B16128.28;46626 B16128.48;46721 B16128.49;46944 B16128.31;47032 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (69823) 67108864, degreeTerms% "13946 1;13949 -1;26271 -1;29453 -1;31800 -1;34245 -1;29984 -1;35975 -1;39845 -1;40234 -1;37201 -1;39654 -1;40044 -1;40727 -1;41544 -1;44494 -1;44621 -1;44698 -1;33713 -1;41332 -1;45238 -1;45504 -1;36448 -1;42443 -1;45765 -1;46289 -1;42254 -1;46497 -1;46626 -1;46721 -1;43121 -1;46882 -1;46944 -1;47032 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13949 B16128.0;26271 B16128.1;29453 B16128.2;31800 B16128.3;34245 B16128.4;29984 B16128.5;35975 B16128.6;39845 B16128.7;40234 B16128.8;37201 B16128.9;39654 B16128.10;40044 B16128.11;40727 B16128.12;41544 B16128.13;44494 B16128.14;44621 B16128.15;44698 B16128.16;33713 B16128.17;41332 B16128.18;45238 B16128.19;45504 B16128.20;36448 B16128.21;42443 B16128.22;45765 B16128.23;46289 B16128.24;42254 B16128.25;46497 B16128.26;46626 B16128.27;46721 B16128.28;43121 B16128.29;46882 B16128.30;46944 B16128.31;47032 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (69823) 67108864, degreeTerms% "13946 1;13949 -1;26271 -1;29453 -1;31800 -1;34245 -1;29984 -1;35975 -1;39845 -1;40234 -1;37201 -1;39654 -1;40044 -1;40727 -1;41544 -1;44494 -1;44621 -1;44698 -1;33713 -1;41332 -1;45238 -1;45504 -1;36448 -1;42443 -1;45765 -1;46289 -1;42254 -1;46497 -1;46626 -1;46721 -1;43121 -1;46882 -1;46944 -1;47032 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-740289) 33554432, degreeTerms% "13946 1;13948 -1;30357 -1;31566 -1;31912 -1;34493 -1;37201 -2;39654 -2;40044 -2;40727 -2;41544 -1;44494 -1;44621 -1;44698 -1;39893 -1;45640 -1;45796 -1;45920 -1;42254 -2;46497 -2;46626 -2;46721 -2;43121 -1;46882 -1;46944 -1;47032 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13948 B16128.33;30357 B16128.34;31566 B16128.35;31912 B16128.68;34493 B16128.37;37201 B16128.9;39654 B16128.10;40044 B16128.11;40727 B16128.12;37201 B16128.38;39654 B16128.39;40044 B16128.40;40727 B16128.41;41544 B16128.13;44494 B16128.14;44621 B16128.15;44698 B16128.16;39893 B16128.42;45640 B16128.43;45796 B16128.64;45920 B16128.45;42254 B16128.25;46497 B16128.26;46626 B16128.27;46721 B16128.28;42254 B16128.46;46497 B16128.47;46626 B16128.48;46721 B16128.49;43121 B16128.29;46882 B16128.30;46944 B16128.31;47032 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (38435) 16777216, degreeTerms% "13946 1;13947 -1;30976 -1;38399 -1;43924 -1;44970 -1;33713 -2;41332 -2;45238 -2;45504 -2;36448 -1;42443 -1;45765 -1;46289 -1;39893 -1;45640 -1;45796 -1;45920 -1;42254 -2;46497 -2;46626 -2;46721 -2;43121 -1;46882 -1;46944 -1;47032 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13947 B16128.33;30976 B16128.50;38399 B16128.51;43924 B16128.52;44970 B16128.53;33713 B16128.17;41332 B16128.18;45238 B16128.19;45504 B16128.20;33713 B16128.54;41332 B16128.55;45238 B16128.56;45504 B16128.57;36448 B16128.21;42443 B16128.22;45765 B16128.23;46289 B16128.24;39893 B16128.42;45640 B16128.43;45796 B16128.64;45920 B16128.45;42254 B16128.25;46497 B16128.26;46626 B16128.27;46721 B16128.28;42254 B16128.46;46497 B16128.47;46626 B16128.48;46721 B16128.49;43121 B16128.29;46882 B16128.30;46944 B16128.31;47032 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-828921) 67108864, degreeTerms% "13952 1;13957 -1;23098 -1;24037 -1;29449 -2;34246 -2;35972 -1;40235 -1;31567 -1;34496 -1;39656 -2;40729 -2;44495 -1;44699 -1;38401 -1;44974 -1;41282 -2;45497 -2;42394 -1;46283 -1;45643 -1;45924 -1;46459 -2;46722 -2;46860 -1;47033 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13957 B16128.33;23098 B16128.58;24037 B16128.59;29449 B16128.2;34246 B16128.4;29449 B16128.60;34246 B16128.61;35972 B16128.6;40235 B16128.8;31567 B16128.35;34496 B16128.37;39656 B16128.10;40729 B16128.12;39656 B16128.39;40729 B16128.41;44495 B16128.14;44699 B16128.16;38401 B16128.51;44974 B16128.53;41282 B16128.18;45497 B16128.20;41282 B16128.55;45497 B16128.57;42394 B16128.22;46283 B16128.24;45643 B16128.43;45924 B16128.45;46459 B16128.69;46722 B16128.28;46459 B16128.70;46722 B16128.49;46860 B16128.71;47033 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-31919) 2097152, degreeTerms% "13952 1;13956 -1;23364 -1;24037 -1;31824 -2;34246 -2;39846 -1;40235 -1;31927 -1;34496 -1;40076 -2;40729 -2;44622 -1;44699 -1;43952 -1;44974 -1;45189 -2;45497 -2;45732 -1;46283 -1;45799 -1;45924 -1;46627 -2;46722 -2;46945 -1;47033 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13956 B16128.33;23364 B16128.62;24037 B16128.59;31824 B16128.3;34246 B16128.4;31824 B16128.63;34246 B16128.61;39846 B16128.7;40235 B16128.8;31927 B16128.36;34496 B16128.37;40076 B16128.11;40729 B16128.12;40076 B16128.40;40729 B16128.41;44622 B16128.15;44699 B16128.16;43952 B16128.52;44974 B16128.53;45189 B16128.19;45497 B16128.20;45189 B16128.56;45497 B16128.57;45732 B16128.23;46283 B16128.24;45799 B16128.64;45924 B16128.45;46627 B16128.74;46722 B16128.28;46627 B16128.75;46722 B16128.49;46945 B16128.31;47033 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-135187) 33554432, degreeTerms% "13952 1;13955 -1;26232 -1;29449 -1;31824 -1;34246 -1;29947 -1;35972 -1;39846 -1;40235 -1;37166 -1;39656 -1;40076 -1;40729 -1;41498 -1;44495 -1;44622 -1;44699 -1;33667 -1;41282 -1;45189 -1;45497 -1;36420 -1;42394 -1;45732 -1;46283 -1;42228 -1;46459 -1;46627 -1;46722 -1;43091 -1;46860 -1;46945 -1;47033 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13955 B16128.0;26232 B16128.1;29449 B16128.2;31824 B16128.3;34246 B16128.4;29947 B16128.5;35972 B16128.6;39846 B16128.7;40235 B16128.8;37166 B16128.9;39656 B16128.10;40076 B16128.11;40729 B16128.12;41498 B16128.13;44495 B16128.14;44622 B16128.15;44699 B16128.16;33667 B16128.17;41282 B16128.18;45189 B16128.19;45497 B16128.20;36420 B16128.21;42394 B16128.22;45732 B16128.23;46283 B16128.24;42228 B16128.72;46459 B16128.69;46627 B16128.74;46722 B16128.28;43091 B16128.29;46860 B16128.71;46945 B16128.31;47033 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-135187) 33554432, degreeTerms% "13952 1;13955 -1;26232 -1;29449 -1;31824 -1;34246 -1;29947 -1;35972 -1;39846 -1;40235 -1;37166 -1;39656 -1;40076 -1;40729 -1;41498 -1;44495 -1;44622 -1;44699 -1;33667 -1;41282 -1;45189 -1;45497 -1;36420 -1;42394 -1;45732 -1;46283 -1;42228 -1;46459 -1;46627 -1;46722 -1;43091 -1;46860 -1;46945 -1;47033 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-328969) 16777216, degreeTerms% "13952 1;13954 -1;30358 -1;31567 -1;31927 -1;34496 -1;37166 -2;39656 -2;40076 -2;40729 -2;41498 -1;44495 -1;44622 -1;44699 -1;39898 -1;45643 -1;45799 -1;45924 -1;42228 -2;46459 -2;46627 -2;46722 -2;43091 -1;46860 -1;46945 -1;47033 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13954 B16128.33;30358 B16128.34;31567 B16128.35;31927 B16128.36;34496 B16128.37;37166 B16128.9;39656 B16128.10;40076 B16128.11;40729 B16128.12;37166 B16128.38;39656 B16128.39;40076 B16128.40;40729 B16128.41;41498 B16128.13;44495 B16128.14;44622 B16128.15;44699 B16128.16;39898 B16128.42;45643 B16128.43;45799 B16128.64;45924 B16128.45;42228 B16128.72;46459 B16128.69;46627 B16128.74;46722 B16128.28;42228 B16128.73;46459 B16128.70;46627 B16128.75;46722 B16128.49;43091 B16128.29;46860 B16128.71;46945 B16128.31;47033 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-29249) 33554432, degreeTerms% "13952 1;13953 -1;30978 -1;38401 -1;43952 -1;44974 -1;33667 -2;41282 -2;45189 -2;45497 -2;36420 -1;42394 -1;45732 -1;46283 -1;39898 -1;45643 -1;45799 -1;45924 -1;42228 -2;46459 -2;46627 -2;46722 -2;43091 -1;46860 -1;46945 -1;47033 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13953 B16128.33;30978 B16128.50;38401 B16128.51;43952 B16128.52;44974 B16128.53;33667 B16128.17;41282 B16128.18;45189 B16128.19;45497 B16128.20;33667 B16128.54;41282 B16128.55;45189 B16128.56;45497 B16128.57;36420 B16128.21;42394 B16128.22;45732 B16128.23;46283 B16128.24;39898 B16128.42;45643 B16128.43;45799 B16128.64;45924 B16128.45;42228 B16128.72;46459 B16128.69;46627 B16128.74;46722 B16128.28;42228 B16128.73;46459 B16128.70;46627 B16128.75;46722 B16128.49;43091 B16128.29;46860 B16128.71;46945 B16128.31;47033 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-386399) 33554432, degreeTerms% "13958 1;13964 -1;23099 -1;24038 -1;29450 -1;34247 -1;29454 -1;34249 -1;35974 -1;40237 -1;31563 -1;34494 -1;39655 -1;40728 -1;39658 -1;40730 -1;44496 -1;44700 -1;38403 -1;44975 -1;41312 -1;45500 -1;41331 -1;45502 -1;42434 -1;46286 -1;45638 -1;45923 -1;46487 -1;46723 -1;46498 -1;46724 -1;46876 -1;47034 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13964 B16128.33;23099 B16128.58;24038 B16128.59;29450 B16128.2;34247 B16128.4;29454 B16128.60;34249 B16128.61;35974 B16128.6;40237 B16128.8;31563 B16128.35;34494 B16128.37;39655 B16128.10;40728 B16128.12;39658 B16128.39;40730 B16128.41;44496 B16128.14;44700 B16128.16;38403 B16128.51;44975 B16128.53;41312 B16128.18;45500 B16128.20;41331 B16128.55;45502 B16128.57;42434 B16128.22;46286 B16128.24;45638 B16128.43;45923 B16128.45;46487 B16128.69;46723 B16128.28;46498 B16128.47;46724 B16128.49;46876 B16128.71;47034 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-524445) 67108864, degreeTerms% "13958 1;13963 -1;23365 -1;24038 -1;31830 -1;34247 -1;31845 -1;34249 -1;39848 -1;40237 -1;31923 -1;34494 -1;40075 -1;40728 -1;40078 -1;40730 -1;44624 -1;44700 -1;43953 -1;44975 -1;45219 -1;45500 -1;45237 -1;45502 -1;45759 -1;46286 -1;45788 -1;45923 -1;46627 -1;46723 -1;46628 -1;46724 -1;46946 -1;47034 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13963 B16128.33;23365 B16128.62;24038 B16128.59;31830 B16128.3;34247 B16128.4;31845 B16128.63;34249 B16128.61;39848 B16128.7;40237 B16128.8;31923 B16128.68;34494 B16128.37;40075 B16128.11;40728 B16128.12;40078 B16128.40;40730 B16128.41;44624 B16128.15;44700 B16128.16;43953 B16128.52;44975 B16128.53;45219 B16128.19;45500 B16128.20;45237 B16128.56;45502 B16128.57;45759 B16128.23;46286 B16128.24;45788 B16128.44;45923 B16128.45;46627 B16128.27;46723 B16128.28;46628 B16128.48;46724 B16128.49;46946 B16128.31;47034 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-55233) 16777216, degreeTerms% "13958 1;13962 -1;26249 -1;29450 -1;31830 -1;34247 -1;29974 -1;35974 -1;39848 -1;40237 -1;37136 -1;39655 -1;40075 -1;40728 -1;41510 -1;44496 -1;44624 -1;44700 -1;33688 -1;41312 -1;45219 -1;45500 -1;36436 -1;42434 -1;45759 -1;46286 -1;42228 -1;46487 -1;46627 -1;46723 -1;43100 -1;46876 -1;46946 -1;47034 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13962 B16128.33;26249 B16128.1;29450 B16128.2;31830 B16128.3;34247 B16128.4;29974 B16128.5;35974 B16128.6;39848 B16128.7;40237 B16128.8;37136 B16128.9;39655 B16128.10;40075 B16128.11;40728 B16128.12;41510 B16128.13;44496 B16128.14;44624 B16128.15;44700 B16128.16;33688 B16128.17;41312 B16128.18;45219 B16128.19;45500 B16128.20;36436 B16128.21;42434 B16128.22;45759 B16128.23;46286 B16128.24;42228 B16128.25;46487 B16128.69;46627 B16128.27;46723 B16128.28;43100 B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-365199) 67108864, degreeTerms% "13958 1;13961 -1;26270 -1;29454 -1;31845 -1;34249 -1;29974 -1;35974 -1;39848 -1;40237 -1;37187 -1;39658 -1;40078 -1;40730 -1;41510 -1;44496 -1;44624 -1;44700 -1;33716 -1;41331 -1;45237 -1;45502 -1;36436 -1;42434 -1;45759 -1;46286 -1;42255 -1;46498 -1;46628 -1;46724 -1;43100 -1;46876 -1;46946 -1;47034 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13961 B16128.33;26270 B16128.67;29454 B16128.60;31845 B16128.63;34249 B16128.61;29974 B16128.5;35974 B16128.6;39848 B16128.7;40237 B16128.8;37187 B16128.38;39658 B16128.39;40078 B16128.40;40730 B16128.41;41510 B16128.13;44496 B16128.14;44624 B16128.15;44700 B16128.16;33716 B16128.54;41331 B16128.55;45237 B16128.56;45502 B16128.57;36436 B16128.21;42434 B16128.22;45759 B16128.23;46286 B16128.24;42255 B16128.73;46498 B16128.47;46628 B16128.48;46724 B16128.49;43100 B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-613971) 67108864, degreeTerms% "13958 1;13960 -1;30337 -1;31563 -1;31923 -1;34494 -1;37136 -1;39655 -1;40075 -1;40728 -1;37187 -1;39658 -1;40078 -1;40730 -1;41510 -1;44496 -1;44624 -1;44700 -1;39895 -1;45638 -1;45788 -1;45923 -1;42228 -1;46487 -1;46627 -1;46723 -1;42255 -1;46498 -1;46628 -1;46724 -1;43100 -1;46876 -1;46946 -1;47034 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13960 B16128.33;30337 B16128.34;31563 B16128.35;31923 B16128.68;34494 B16128.37;37136 B16128.9;39655 B16128.10;40075 B16128.11;40728 B16128.12;37187 B16128.38;39658 B16128.39;40078 B16128.40;40730 B16128.41;41510 B16128.13;44496 B16128.14;44624 B16128.15;44700 B16128.16;39895 B16128.42;45638 B16128.43;45788 B16128.44;45923 B16128.45;42228 B16128.25;46487 B16128.69;46627 B16128.27;46723 B16128.28;42255 B16128.73;46498 B16128.47;46628 B16128.48;46724 B16128.49;43100 B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-258943) 67108864, degreeTerms% "13958 1;13959 -1;30980 -1;38403 -1;43953 -1;44975 -1;33688 -1;41312 -1;45219 -1;45500 -1;33716 -1;41331 -1;45237 -1;45502 -1;36436 -1;42434 -1;45759 -1;46286 -1;39895 -1;45638 -1;45788 -1;45923 -1;42228 -1;46487 -1;46627 -1;46723 -1;42255 -1;46498 -1;46628 -1;46724 -1;43100 -1;46876 -1;46946 -1;47034 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13959 B16128.33;30980 B16128.50;38403 B16128.51;43953 B16128.52;44975 B16128.53;33688 B16128.17;41312 B16128.18;45219 B16128.19;45500 B16128.20;33716 B16128.54;41331 B16128.55;45237 B16128.56;45502 B16128.57;36436 B16128.21;42434 B16128.22;45759 B16128.23;46286 B16128.24;39895 B16128.42;45638 B16128.43;45788 B16128.44;45923 B16128.45;42228 B16128.25;46487 B16128.69;46627 B16128.27;46723 B16128.28;42255 B16128.73;46498 B16128.47;46628 B16128.48;46724 B16128.49;43100 B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16176
end
