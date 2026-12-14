module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10752
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-109181) 33554432, degreeTerms% "03399 1;03400 -1;12117 -1;13838 -1;13270 -2;14918 -2;14571 -1;15318 -1;14047 -1;15463 -1;15034 -2;15585 -2;15373 -1;15758 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03400 B10752.0;12117 B10752.1;13270 B10752.2;13270 B10752.3;14571 B10752.4;13838 B10752.5;14918 B10752.6;14918 B10752.7;15318 B10752.8;14047 B10752.9;15034 B10752.10;15034 B10752.11;15373 B10752.12;15463 B10752.13;15585 B10752.14;15585 B10752.15;15758 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-168157) 8388608, degreeTerms% "08915 1;08920 -1;17824 -1;19661 -2;20996 -1;22852 -1;26906 -2;30828 -1;23077 -1;27119 -2;31096 -1;30669 -1;36910 -2;37980 -1;32562 -1;32790 -2;33890 -1;38192 -1;38761 -2;39809 -1;38405 -1;39046 -2;39862 -1;39978 -1;40156 -2;40315 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08920 B10752.17;17824 B10752.18;19661 B10752.19;19661 B10752.20;20996 B10752.21;22852 B10752.22;26906 B10752.23;26906 B10752.24;30828 B10752.25;23077 B10752.26;27119 B10752.27;27119 B10752.28;31096 B10752.29;30669 B10752.30;36910 B10752.31;36910 B10752.32;37980 B10752.33;32562 B10752.34;32790 B10752.35;32790 B10752.36;33890 B10752.37;38192 B10752.38;38761 B10752.39;38761 B10752.40;39809 B10752.41;38405 B10752.42;39046 B10752.43;39046 B10752.44;39862 B10752.45;39978 B10752.46;40156 B10752.47;40156 B10752.48;40315 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-957919) 67108864, degreeTerms% "08915 1;08919 -1;18562 -1;19661 -1;20394 -1;20996 -1;26460 -1;26906 -1;28969 -1;30828 -1;26774 -1;27119 -1;30940 -1;31096 -1;36818 -1;36910 -1;37925 -1;37980 -1;28724 -1;32790 -1;29954 -1;33890 -1;37143 -1;38761 -1;37521 -1;39809 -1;38955 -1;39046 -1;39825 -1;39862 -1;40051 -1;40156 -1;40239 -1;40315 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08919 B10752.50;18562 B10752.51;19661 B10752.19;20394 B10752.52;20996 B10752.21;26460 B10752.53;26906 B10752.23;28969 B10752.54;30828 B10752.25;26774 B10752.55;27119 B10752.27;30940 B10752.56;31096 B10752.29;36818 B10752.57;36910 B10752.31;37925 B10752.58;37980 B10752.33;28724 B10752.59;32790 B10752.35;29954 B10752.60;33890 B10752.37;37143 B10752.61;38761 B10752.39;37521 B10752.62;39809 B10752.41;38955 B10752.63;39046 B10752.43;39825 B10752.64;39862 B10752.45;40051 B10752.65;40156 B10752.47;40239 B10752.66;40315 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-957919) 67108864, degreeTerms% "08915 1;08919 -1;18562 -1;19661 -1;20394 -1;20996 -1;26460 -1;26906 -1;28969 -1;30828 -1;26774 -1;27119 -1;30940 -1;31096 -1;36818 -1;36910 -1;37925 -1;37980 -1;28724 -1;32790 -1;29954 -1;33890 -1;37143 -1;38761 -1;37521 -1;39809 -1;38955 -1;39046 -1;39825 -1;39862 -1;40051 -1;40156 -1;40239 -1;40315 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-464547) 67108864, degreeTerms% "08915 1;08918 -1;22506 -1;22852 -1;26460 -2;26906 -2;28969 -1;30828 -1;30333 -1;30669 -1;36818 -2;36910 -2;37925 -1;37980 -1;37018 -1;38192 -1;37143 -2;38761 -2;37521 -1;39809 -1;39917 -1;39978 -1;40051 -2;40156 -2;40239 -1;40315 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08918 B10752.17;22506 B10752.67;22852 B10752.22;26460 B10752.53;26906 B10752.23;26460 B10752.68;26906 B10752.24;28969 B10752.54;30828 B10752.25;30333 B10752.69;30669 B10752.30;36818 B10752.57;36910 B10752.31;36818 B10752.70;36910 B10752.32;37925 B10752.58;37980 B10752.33;37018 B10752.71;38192 B10752.38;37143 B10752.61;38761 B10752.39;37143 B10752.72;38761 B10752.40;37521 B10752.62;39809 B10752.41;39917 B10752.73;39978 B10752.46;40051 B10752.65;40156 B10752.47;40051 B10752.74;40156 B10752.48;40239 B10752.66;40315 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (165219) 8388608, degreeTerms% "08915 1;08917 -1;22579 -1;23077 -1;26774 -2;27119 -2;30940 -1;31096 -1;30333 -1;30669 -1;36818 -2;36910 -2;37925 -1;37980 -1;38354 -1;38405 -1;38955 -2;39046 -2;39825 -1;39862 -1;39917 -1;39978 -1;40051 -2;40156 -2;40239 -1;40315 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08917 B10752.17;22579 B10752.75;23077 B10752.26;26774 B10752.55;27119 B10752.27;26774 B10752.76;27119 B10752.28;30940 B10752.56;31096 B10752.29;30333 B10752.69;30669 B10752.30;36818 B10752.57;36910 B10752.31;36818 B10752.70;36910 B10752.32;37925 B10752.58;37980 B10752.33;38354 B10752.77;38405 B10752.42;38955 B10752.63;39046 B10752.43;38955 B10752.78;39046 B10752.44;39825 B10752.64;39862 B10752.45;39917 B10752.73;39978 B10752.46;40051 B10752.65;40156 B10752.47;40051 B10752.74;40156 B10752.48;40239 B10752.66;40315 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2380061) 67108864, degreeTerms% "08915 1;08916 -1;28111 -1;32562 -1;28724 -2;32790 -2;29954 -1;33890 -1;37018 -1;38192 -1;37143 -2;38761 -2;37521 -1;39809 -1;38354 -1;38405 -1;38955 -2;39046 -2;39825 -1;39862 -1;39917 -1;39978 -1;40051 -2;40156 -2;40239 -1;40315 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08916 B10752.17;28111 B10752.79;32562 B10752.34;28724 B10752.59;32790 B10752.35;28724 B10752.80;32790 B10752.36;29954 B10752.60;33890 B10752.37;37018 B10752.71;38192 B10752.38;37143 B10752.61;38761 B10752.39;37143 B10752.72;38761 B10752.40;37521 B10752.62;39809 B10752.41;38354 B10752.77;38405 B10752.42;38955 B10752.63;39046 B10752.43;38955 B10752.78;39046 B10752.44;39825 B10752.64;39862 B10752.45;39917 B10752.73;39978 B10752.46;40051 B10752.65;40156 B10752.47;40051 B10752.74;40156 B10752.48;40239 B10752.66;40315 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-600301) 33554432, degreeTerms% "03449 1;03452 -1;08927 -1;10771 -1;10882 -1;11677 -1;13400 -1;14154 -1;14265 -1;14457 -1;13845 -1;14932 -1;15062 -1;15349 -1;15433 -1;15606 -1;15673 -1;15776 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03452 B10752.0;08927 B10752.81;10771 B10752.82;10882 B10752.83;11677 B10752.84;13400 B10752.85;14154 B10752.86;14265 B10752.87;14457 B10752.88;13845 B10752.5;14932 B10752.6;15062 B10752.7;15349 B10752.8;15433 B10752.13;15606 B10752.14;15673 B10752.15;15776 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-329489) 16777216, degreeTerms% "03449 1;03461 -1;06907 -1;10771 -1;08194 -1;11677 -1;10814 -1;14154 -1;11721 -1;14457 -1;13284 -1;14932 -1;14584 -1;15349 -1;15034 -1;15606 -1;15397 -1;15776 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03461 B10752.0;06907 B10752.89;08194 B10752.90;10771 B10752.82;11677 B10752.84;10814 B10752.91;11721 B10752.92;14154 B10752.86;14457 B10752.88;13284 B10752.2;14584 B10752.4;14932 B10752.6;15349 B10752.8;15034 B10752.93;15397 B10752.12;15606 B10752.14;15776 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-540543) 67108864, degreeTerms% "03449 1;03456 -1;06990 -1;10882 -1;08194 -1;11677 -1;10907 -1;14265 -1;11721 -1;14457 -1;13379 -1;15062 -1;14584 -1;15349 -1;15110 -1;15673 -1;15397 -1;15776 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03456 B10752.0;06990 B10752.94;08194 B10752.90;10882 B10752.83;11677 B10752.84;10907 B10752.95;11721 B10752.92;14265 B10752.87;14457 B10752.88;13379 B10752.3;14584 B10752.4;15062 B10752.7;15349 B10752.8;15110 B10752.11;15397 B10752.12;15673 B10752.15;15776 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-342353) 67108864, degreeTerms% "03449 1;03451 -1;08991 -1;13400 -1;10814 -1;14154 -1;10907 -1;14265 -1;11721 -1;14457 -1;13928 -1;15433 -1;15034 -1;15606 -1;15110 -1;15673 -1;15397 -1;15776 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03451 B10752.0;08991 B10752.96;10814 B10752.91;10907 B10752.95;11721 B10752.92;13400 B10752.85;14154 B10752.86;14265 B10752.87;14457 B10752.88;13928 B10752.9;15034 B10752.93;15110 B10752.11;15397 B10752.12;15433 B10752.13;15606 B10752.14;15673 B10752.15;15776 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-222619) 16777216, degreeTerms% "03449 1;03450 -1;12128 -1;13845 -1;13284 -1;14932 -1;13379 -1;15062 -1;14584 -1;15349 -1;13928 -1;15433 -1;15034 -1;15606 -1;15110 -1;15673 -1;15397 -1;15776 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03450 B10752.0;12128 B10752.1;13284 B10752.2;13379 B10752.3;14584 B10752.4;13845 B10752.5;14932 B10752.6;15062 B10752.7;15349 B10752.8;13928 B10752.9;15034 B10752.93;15110 B10752.11;15397 B10752.12;15433 B10752.13;15606 B10752.14;15673 B10752.15;15776 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (40891) 8388608, degreeTerms% "08921 1;08927 -1;17825 -1;19662 -1;19672 -1;20997 -1;22844 -1;26907 -1;26918 -1;30829 -1;23078 -1;27121 -1;27132 -1;31098 -1;30660 -1;36911 -1;36920 -1;37981 -1;32566 -1;32795 -1;32829 -1;33896 -1;38193 -1;38762 -1;38767 -1;39810 -1;38406 -1;39047 -1;39058 -1;39863 -1;39979 -1;40157 -1;40165 -1;40316 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08927 B10752.17;17825 B10752.18;19662 B10752.19;19672 B10752.20;20997 B10752.21;22844 B10752.22;26907 B10752.23;26918 B10752.24;30829 B10752.25;23078 B10752.26;27121 B10752.27;27132 B10752.28;31098 B10752.29;30660 B10752.30;36911 B10752.31;36920 B10752.32;37981 B10752.33;32566 B10752.34;32795 B10752.35;32829 B10752.36;33896 B10752.37;38193 B10752.38;38762 B10752.39;38767 B10752.40;39810 B10752.41;38406 B10752.42;39047 B10752.43;39058 B10752.44;39863 B10752.45;39979 B10752.46;40157 B10752.47;40165 B10752.48;40316 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1153495) 67108864, degreeTerms% "08921 1;08926 -1;18563 -1;19662 -1;20397 -1;20997 -1;26460 -1;26907 -1;28973 -1;30829 -1;26775 -1;27121 -1;30941 -1;31098 -1;36818 -1;36911 -1;37926 -1;37981 -1;28729 -1;32795 -1;29959 -1;33896 -1;37146 -1;38762 -1;37525 -1;39810 -1;38956 -1;39047 -1;39826 -1;39863 -1;40052 -1;40157 -1;40240 -1;40316 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08926 B10752.17;18563 B10752.51;19662 B10752.19;20397 B10752.52;20997 B10752.21;26460 B10752.97;26907 B10752.23;28973 B10752.54;30829 B10752.25;26775 B10752.55;27121 B10752.27;30941 B10752.56;31098 B10752.29;36818 B10752.98;36911 B10752.31;37926 B10752.58;37981 B10752.33;28729 B10752.59;32795 B10752.35;29959 B10752.60;33896 B10752.37;37146 B10752.61;38762 B10752.39;37525 B10752.62;39810 B10752.41;38956 B10752.63;39047 B10752.43;39826 B10752.64;39863 B10752.45;40052 B10752.65;40157 B10752.47;40240 B10752.66;40316 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-679883) 33554432, degreeTerms% "08921 1;08925 -1;18598 -1;19672 -1;20397 -1;20997 -1;26467 -1;26918 -1;28973 -1;30829 -1;26785 -1;27132 -1;30941 -1;31098 -1;36826 -1;36920 -1;37926 -1;37981 -1;28759 -1;32829 -1;29959 -1;33896 -1;37180 -1;38767 -1;37525 -1;39810 -1;38967 -1;39058 -1;39826 -1;39863 -1;40060 -1;40165 -1;40240 -1;40316 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08925 B10752.17;18598 B10752.99;19672 B10752.20;20397 B10752.52;20997 B10752.21;26467 B10752.68;26918 B10752.24;28973 B10752.54;30829 B10752.25;26785 B10752.76;27132 B10752.28;30941 B10752.56;31098 B10752.29;36826 B10752.70;36920 B10752.32;37926 B10752.58;37981 B10752.33;28759 B10752.80;32829 B10752.36;29959 B10752.60;33896 B10752.37;37180 B10752.72;38767 B10752.40;37525 B10752.62;39810 B10752.41;38967 B10752.78;39058 B10752.44;39826 B10752.64;39863 B10752.45;40060 B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (134375) 33554432, degreeTerms% "08921 1;08924 -1;22501 -1;22844 -1;26460 -1;26907 -1;26467 -1;26918 -1;28973 -1;30829 -1;30325 -1;30660 -1;36818 -1;36911 -1;36826 -1;36920 -1;37926 -1;37981 -1;37021 -1;38193 -1;37146 -1;38762 -1;37180 -1;38767 -1;37525 -1;39810 -1;39918 -1;39979 -1;40052 -1;40157 -1;40060 -1;40165 -1;40240 -1;40316 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08924 B10752.17;22501 B10752.67;22844 B10752.22;26460 B10752.97;26907 B10752.23;26467 B10752.68;26918 B10752.24;28973 B10752.54;30829 B10752.25;30325 B10752.69;30660 B10752.30;36818 B10752.98;36911 B10752.31;36826 B10752.70;36920 B10752.32;37926 B10752.58;37981 B10752.33;37021 B10752.71;38193 B10752.38;37146 B10752.61;38762 B10752.39;37180 B10752.72;38767 B10752.40;37525 B10752.62;39810 B10752.41;39918 B10752.73;39979 B10752.46;40052 B10752.65;40157 B10752.47;40060 B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1231435) 67108864, degreeTerms% "08921 1;08923 -1;22580 -1;23078 -1;26775 -1;27121 -1;26785 -1;27132 -1;30941 -1;31098 -1;30325 -1;30660 -1;36818 -1;36911 -1;36826 -1;36920 -1;37926 -1;37981 -1;38355 -1;38406 -1;38956 -1;39047 -1;38967 -1;39058 -1;39826 -1;39863 -1;39918 -1;39979 -1;40052 -1;40157 -1;40060 -1;40165 -1;40240 -1;40316 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08923 B10752.17;22580 B10752.75;23078 B10752.26;26775 B10752.55;27121 B10752.27;26785 B10752.76;27132 B10752.28;30941 B10752.56;31098 B10752.29;30325 B10752.69;30660 B10752.30;36818 B10752.98;36911 B10752.31;36826 B10752.70;36920 B10752.32;37926 B10752.58;37981 B10752.33;38355 B10752.77;38406 B10752.42;38956 B10752.63;39047 B10752.43;38967 B10752.78;39058 B10752.44;39826 B10752.64;39863 B10752.45;39918 B10752.73;39979 B10752.46;40052 B10752.65;40157 B10752.47;40060 B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-346447) 16777216, degreeTerms% "08921 1;08922 -1;28116 -1;32566 -1;28729 -1;32795 -1;28759 -1;32829 -1;29959 -1;33896 -1;37021 -1;38193 -1;37146 -1;38762 -1;37180 -1;38767 -1;37525 -1;39810 -1;38355 -1;38406 -1;38956 -1;39047 -1;38967 -1;39058 -1;39826 -1;39863 -1;39918 -1;39979 -1;40052 -1;40157 -1;40060 -1;40165 -1;40240 -1;40316 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08922 B10752.17;28116 B10752.79;32566 B10752.34;28729 B10752.59;32795 B10752.35;28759 B10752.80;32829 B10752.36;29959 B10752.60;33896 B10752.37;37021 B10752.71;38193 B10752.38;37146 B10752.61;38762 B10752.39;37180 B10752.72;38767 B10752.40;37525 B10752.62;39810 B10752.41;38355 B10752.77;38406 B10752.42;38956 B10752.63;39047 B10752.43;38967 B10752.78;39058 B10752.44;39826 B10752.64;39863 B10752.45;39918 B10752.73;39979 B10752.46;40052 B10752.65;40157 B10752.47;40060 B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-422019) 67108864, degreeTerms% "08928 1;08934 -1;17826 -1;19664 -1;19674 -1;20998 -1;22854 -1;26909 -1;26920 -1;30830 -1;23080 -1;27122 -1;27133 -1;31099 -1;30671 -1;36912 -1;36921 -1;37982 -1;32565 -1;32794 -1;32828 -1;33895 -1;38194 -1;38763 -1;38768 -1;39811 -1;38407 -1;39048 -1;39059 -1;39864 -1;39980 -1;40158 -1;40166 -1;40317 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08934 B10752.17;17826 B10752.18;19664 B10752.19;19674 B10752.20;20998 B10752.21;22854 B10752.22;26909 B10752.23;26920 B10752.24;30830 B10752.25;23080 B10752.26;27122 B10752.27;27133 B10752.28;31099 B10752.29;30671 B10752.30;36912 B10752.31;36921 B10752.32;37982 B10752.33;32565 B10752.34;32794 B10752.35;32828 B10752.36;33895 B10752.37;38194 B10752.38;38763 B10752.39;38768 B10752.40;39811 B10752.41;38407 B10752.42;39048 B10752.43;39059 B10752.44;39864 B10752.45;39980 B10752.46;40158 B10752.47;40166 B10752.48;40317 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-894305) 67108864, degreeTerms% "08928 1;08933 -1;18564 -1;19664 -1;20398 -1;20998 -1;26461 -1;26909 -1;28974 -1;30830 -1;26776 -1;27122 -1;30942 -1;31099 -1;36819 -1;36912 -1;37927 -1;37982 -1;28727 -1;32794 -1;29958 -1;33895 -1;37147 -1;38763 -1;37526 -1;39811 -1;38957 -1;39048 -1;39827 -1;39864 -1;40053 -1;40158 -1;40241 -1;40317 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08933 B10752.17;18564 B10752.51;19664 B10752.19;20398 B10752.52;20998 B10752.21;26461 B10752.53;26909 B10752.23;28974 B10752.54;30830 B10752.25;26776 B10752.55;27122 B10752.27;30942 B10752.56;31099 B10752.29;36819 B10752.57;36912 B10752.31;37927 B10752.58;37982 B10752.33;28727 B10752.59;32794 B10752.35;29958 B10752.60;33895 B10752.37;37147 B10752.61;38763 B10752.39;37526 B10752.62;39811 B10752.41;38957 B10752.63;39048 B10752.43;39827 B10752.64;39864 B10752.45;40053 B10752.65;40158 B10752.47;40241 B10752.66;40317 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-109985) 33554432, degreeTerms% "08928 1;08932 -1;18599 -1;19674 -1;20398 -1;20998 -1;26468 -1;26920 -1;28974 -1;30830 -1;26786 -1;27133 -1;30942 -1;31099 -1;36827 -1;36921 -1;37927 -1;37982 -1;28757 -1;32828 -1;29958 -1;33895 -1;37181 -1;38768 -1;37526 -1;39811 -1;38968 -1;39059 -1;39827 -1;39864 -1;40061 -1;40166 -1;40241 -1;40317 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08932 B10752.17;18599 B10752.99;19674 B10752.20;20398 B10752.52;20998 B10752.21;26468 B10752.68;26920 B10752.24;28974 B10752.54;30830 B10752.25;26786 B10752.76;27133 B10752.28;30942 B10752.56;31099 B10752.29;36827 B10752.70;36921 B10752.32;37927 B10752.58;37982 B10752.33;28757 B10752.80;32828 B10752.36;29958 B10752.60;33895 B10752.37;37181 B10752.72;38768 B10752.40;37526 B10752.62;39811 B10752.41;38968 B10752.78;39059 B10752.44;39827 B10752.64;39864 B10752.45;40061 B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (223809) 67108864, degreeTerms% "08928 1;08931 -1;22507 -1;22854 -1;26461 -1;26909 -1;26468 -1;26920 -1;28974 -1;30830 -1;30334 -1;30671 -1;36819 -1;36912 -1;36827 -1;36921 -1;37927 -1;37982 -1;37022 -1;38194 -1;37147 -1;38763 -1;37181 -1;38768 -1;37526 -1;39811 -1;39919 -1;39980 -1;40053 -1;40158 -1;40061 -1;40166 -1;40241 -1;40317 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08931 B10752.17;22507 B10752.67;22854 B10752.22;26461 B10752.53;26909 B10752.23;26468 B10752.68;26920 B10752.24;28974 B10752.54;30830 B10752.25;30334 B10752.69;30671 B10752.30;36819 B10752.57;36912 B10752.31;36827 B10752.70;36921 B10752.32;37927 B10752.58;37982 B10752.33;37022 B10752.71;38194 B10752.38;37147 B10752.61;38763 B10752.39;37181 B10752.72;38768 B10752.40;37526 B10752.62;39811 B10752.41;39919 B10752.73;39980 B10752.46;40053 B10752.65;40158 B10752.47;40061 B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-234417) 16777216, degreeTerms% "08928 1;08930 -1;22581 -1;23080 -1;26776 -1;27122 -1;26786 -1;27133 -1;30942 -1;31099 -1;30334 -1;30671 -1;36819 -1;36912 -1;36827 -1;36921 -1;37927 -1;37982 -1;38356 -1;38407 -1;38957 -1;39048 -1;38968 -1;39059 -1;39827 -1;39864 -1;39919 -1;39980 -1;40053 -1;40158 -1;40061 -1;40166 -1;40241 -1;40317 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08930 B10752.17;22581 B10752.75;23080 B10752.26;26776 B10752.55;27122 B10752.27;26786 B10752.76;27133 B10752.28;30942 B10752.56;31099 B10752.29;30334 B10752.69;30671 B10752.30;36819 B10752.57;36912 B10752.31;36827 B10752.70;36921 B10752.32;37927 B10752.58;37982 B10752.33;38356 B10752.77;38407 B10752.42;38957 B10752.63;39048 B10752.43;38968 B10752.78;39059 B10752.44;39827 B10752.64;39864 B10752.45;39919 B10752.73;39980 B10752.46;40053 B10752.65;40158 B10752.47;40061 B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (201177) 67108864, degreeTerms% "08928 1;08929 -1;28114 -1;32565 -1;28727 -1;32794 -1;28757 -1;32828 -1;29958 -1;33895 -1;37022 -1;38194 -1;37147 -1;38763 -1;37181 -1;38768 -1;37526 -1;39811 -1;38356 -1;38407 -1;38957 -1;39048 -1;38968 -1;39059 -1;39827 -1;39864 -1;39919 -1;39980 -1;40053 -1;40158 -1;40061 -1;40166 -1;40241 -1;40317 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08929 B10752.17;28114 B10752.79;32565 B10752.34;28727 B10752.59;32794 B10752.35;28757 B10752.80;32828 B10752.36;29958 B10752.60;33895 B10752.37;37022 B10752.71;38194 B10752.38;37147 B10752.61;38763 B10752.39;37181 B10752.72;38768 B10752.40;37526 B10752.62;39811 B10752.41;38356 B10752.77;38407 B10752.42;38957 B10752.63;39048 B10752.43;38968 B10752.78;39059 B10752.44;39827 B10752.64;39864 B10752.45;39919 B10752.73;39980 B10752.46;40053 B10752.65;40158 B10752.47;40061 B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-18009) 2097152, degreeTerms% "03292 1;03295 -1;08941 -1;10736 -1;10763 -1;11614 -1;13398 -1;14061 -1;14080 -1;14406 -1;13880 -1;14890 -1;14917 -1;15268 -1;15430 -1;15523 -1;15536 -1;15712 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03295 B10752.0;08941 B10752.81;10736 B10752.100;10763 B10752.101;11614 B10752.84;13398 B10752.102;14061 B10752.86;14080 B10752.87;14406 B10752.88;13880 B10752.5;14890 B10752.103;14917 B10752.104;15268 B10752.8;15430 B10752.105;15523 B10752.14;15536 B10752.15;15712 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-488815) 33554432, degreeTerms% "03292 1;03304 -1;06821 -1;10736 -1;08144 -1;11614 -1;10741 -1;14061 -1;11620 -1;14406 -1;13198 -1;14890 -1;14545 -1;15268 -1;14907 -1;15523 -1;15273 -1;15712 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03304 B10752.0;06821 B10752.89;08144 B10752.90;10736 B10752.100;11614 B10752.84;10741 B10752.106;11620 B10752.92;14061 B10752.86;14406 B10752.88;13198 B10752.2;14545 B10752.4;14890 B10752.103;15268 B10752.8;14907 B10752.10;15273 B10752.12;15523 B10752.14;15712 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-806097) 67108864, degreeTerms% "03292 1;03299 -1;06840 -1;10763 -1;08144 -1;11614 -1;10769 -1;14080 -1;11620 -1;14406 -1;13223 -1;14917 -1;14545 -1;15268 -1;14928 -1;15536 -1;15273 -1;15712 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03299 B10752.0;06840 B10752.94;08144 B10752.90;10763 B10752.101;11614 B10752.84;10769 B10752.95;11620 B10752.92;14080 B10752.87;14406 B10752.88;13223 B10752.3;14545 B10752.4;14917 B10752.104;15268 B10752.8;14928 B10752.11;15273 B10752.12;15536 B10752.15;15712 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-503299) 33554432, degreeTerms% "03292 1;03294 -1;09037 -1;13398 -1;10741 -1;14061 -1;10769 -1;14080 -1;11620 -1;14406 -1;14033 -1;15430 -1;14907 -1;15523 -1;14928 -1;15536 -1;15273 -1;15712 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03294 B10752.0;09037 B10752.96;10741 B10752.106;10769 B10752.95;11620 B10752.92;13398 B10752.102;14061 B10752.86;14080 B10752.87;14406 B10752.88;14033 B10752.9;14907 B10752.10;14928 B10752.11;15273 B10752.12;15430 B10752.105;15523 B10752.14;15536 B10752.15;15712 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-407559) 67108864, degreeTerms% "03292 1;03293 -1;12092 -1;13880 -1;13198 -1;14890 -1;13223 -1;14917 -1;14545 -1;15268 -1;14033 -1;15430 -1;14907 -1;15523 -1;14928 -1;15536 -1;15273 -1;15712 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03293 B10752.0;12092 B10752.1;13198 B10752.2;13223 B10752.3;14545 B10752.4;13880 B10752.5;14890 B10752.103;14917 B10752.104;15268 B10752.8;14033 B10752.9;14907 B10752.10;14928 B10752.11;15273 B10752.12;15430 B10752.105;15523 B10752.14;15536 B10752.15;15712 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (264265) 67108864, degreeTerms% "08935 1;08941 -1;17827 -1;19665 -1;19675 -1;20999 -1;22858 -1;26910 -1;26921 -1;30831 -1;23084 -1;27123 -1;27134 -1;31100 -1;30678 -1;36913 -1;36922 -1;37983 -1;32553 -1;32775 -1;32779 -1;33878 -1;38197 -1;38748 -1;38752 -1;39802 -1;38410 -1;39052 -1;39063 -1;39869 -1;39981 -1;40159 -1;40167 -1;40318 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08941 B10752.17;17827 B10752.18;19665 B10752.19;19675 B10752.20;20999 B10752.21;22858 B10752.22;26910 B10752.23;26921 B10752.24;30831 B10752.25;23084 B10752.26;27123 B10752.27;27134 B10752.28;31100 B10752.29;30678 B10752.30;36913 B10752.31;36922 B10752.32;37983 B10752.33;32553 B10752.34;32775 B10752.35;32779 B10752.36;33878 B10752.37;38197 B10752.38;38748 B10752.107;38752 B10752.108;39802 B10752.109;38410 B10752.42;39052 B10752.43;39063 B10752.44;39869 B10752.45;39981 B10752.46;40159 B10752.47;40167 B10752.48;40318 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3529) 2097152, degreeTerms% "08935 1;08940 -1;18558 -1;19665 -1;20386 -1;20999 -1;26462 -1;26910 -1;28958 -1;30831 -1;26778 -1;27123 -1;30943 -1;31100 -1;36820 -1;36913 -1;37928 -1;37983 -1;28710 -1;32775 -1;29943 -1;33878 -1;37128 -1;38748 -1;37512 -1;39802 -1;38961 -1;39052 -1;39832 -1;39869 -1;40054 -1;40159 -1;40242 -1;40318 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08940 B10752.17;18558 B10752.51;19665 B10752.19;20386 B10752.52;20999 B10752.21;26462 B10752.53;26910 B10752.23;28958 B10752.54;30831 B10752.25;26778 B10752.55;27123 B10752.27;30943 B10752.56;31100 B10752.29;36820 B10752.57;36913 B10752.31;37928 B10752.58;37983 B10752.33;28710 B10752.59;32775 B10752.35;29943 B10752.60;33878 B10752.37;37128 B10752.61;38748 B10752.107;37512 B10752.62;39802 B10752.109;38961 B10752.63;39052 B10752.43;39832 B10752.64;39869 B10752.45;40054 B10752.65;40159 B10752.47;40242 B10752.66;40318 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-13265) 16777216, degreeTerms% "08935 1;08939 -1;18571 -1;19675 -1;20386 -1;20999 -1;26469 -1;26921 -1;28958 -1;30831 -1;26788 -1;27134 -1;30943 -1;31100 -1;36828 -1;36922 -1;37928 -1;37983 -1;28714 -1;32779 -1;29943 -1;33878 -1;37132 -1;38752 -1;37512 -1;39802 -1;38972 -1;39063 -1;39832 -1;39869 -1;40062 -1;40167 -1;40242 -1;40318 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08939 B10752.17;18571 B10752.99;19675 B10752.20;20386 B10752.52;20999 B10752.21;26469 B10752.68;26921 B10752.24;28958 B10752.54;30831 B10752.25;26788 B10752.76;27134 B10752.28;30943 B10752.56;31100 B10752.29;36828 B10752.70;36922 B10752.32;37928 B10752.58;37983 B10752.33;28714 B10752.80;32779 B10752.36;29943 B10752.60;33878 B10752.37;37132 B10752.72;38752 B10752.108;37512 B10752.62;39802 B10752.109;38972 B10752.78;39063 B10752.44;39832 B10752.64;39869 B10752.45;40062 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-21535) 2097152, degreeTerms% "08935 1;08938 -1;22511 -1;22858 -1;26462 -1;26910 -1;26469 -1;26921 -1;28958 -1;30831 -1;30341 -1;30678 -1;36820 -1;36913 -1;36828 -1;36922 -1;37928 -1;37983 -1;37010 -1;38197 -1;37128 -1;38748 -1;37132 -1;38752 -1;37512 -1;39802 -1;39920 -1;39981 -1;40054 -1;40159 -1;40062 -1;40167 -1;40242 -1;40318 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08938 B10752.17;22511 B10752.67;22858 B10752.22;26462 B10752.53;26910 B10752.23;26469 B10752.68;26921 B10752.24;28958 B10752.54;30831 B10752.25;30341 B10752.69;30678 B10752.30;36820 B10752.57;36913 B10752.31;36828 B10752.70;36922 B10752.32;37928 B10752.58;37983 B10752.33;37010 B10752.71;38197 B10752.38;37128 B10752.61;38748 B10752.107;37132 B10752.72;38752 B10752.108;37512 B10752.62;39802 B10752.109;39920 B10752.73;39981 B10752.46;40054 B10752.65;40159 B10752.47;40062 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8833) 33554432, degreeTerms% "08935 1;08937 -1;22585 -1;23084 -1;26778 -1;27123 -1;26788 -1;27134 -1;30943 -1;31100 -1;30341 -1;30678 -1;36820 -1;36913 -1;36828 -1;36922 -1;37928 -1;37983 -1;38359 -1;38410 -1;38961 -1;39052 -1;38972 -1;39063 -1;39832 -1;39869 -1;39920 -1;39981 -1;40054 -1;40159 -1;40062 -1;40167 -1;40242 -1;40318 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08937 B10752.17;22585 B10752.75;23084 B10752.26;26778 B10752.55;27123 B10752.27;26788 B10752.76;27134 B10752.28;30943 B10752.56;31100 B10752.29;30341 B10752.69;30678 B10752.30;36820 B10752.57;36913 B10752.31;36828 B10752.70;36922 B10752.32;37928 B10752.58;37983 B10752.33;38359 B10752.77;38410 B10752.42;38961 B10752.63;39052 B10752.43;38972 B10752.78;39063 B10752.44;39832 B10752.64;39869 B10752.45;39920 B10752.73;39981 B10752.46;40054 B10752.65;40159 B10752.47;40062 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-656837) 33554432, degreeTerms% "08935 1;08936 -1;28102 -1;32553 -1;28710 -1;32775 -1;28714 -1;32779 -1;29943 -1;33878 -1;37010 -1;38197 -1;37128 -1;38748 -1;37132 -1;38752 -1;37512 -1;39802 -1;38359 -1;38410 -1;38961 -1;39052 -1;38972 -1;39063 -1;39832 -1;39869 -1;39920 -1;39981 -1;40054 -1;40159 -1;40062 -1;40167 -1;40242 -1;40318 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08936 B10752.17;28102 B10752.79;32553 B10752.34;28710 B10752.59;32775 B10752.35;28714 B10752.80;32779 B10752.36;29943 B10752.60;33878 B10752.37;37010 B10752.71;38197 B10752.38;37128 B10752.61;38748 B10752.107;37132 B10752.72;38752 B10752.108;37512 B10752.62;39802 B10752.109;38359 B10752.77;38410 B10752.42;38961 B10752.63;39052 B10752.43;38972 B10752.78;39063 B10752.44;39832 B10752.64;39869 B10752.45;39920 B10752.73;39981 B10752.46;40054 B10752.65;40159 B10752.47;40062 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (78851) 33554432, degreeTerms% "03359 1;03361 -1;08948 -1;10743 -1;10881 -1;11646 -1;13423 -1;14112 -1;14251 -1;14428 -1;13887 -1;14911 -1;15061 -1;15311 -1;15460 -1;15573 -1;15641 -1;15746 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03361 B10752.0;08948 B10752.96;10743 B10752.91;10881 B10752.95;11646 B10752.92;13423 B10752.102;14112 B10752.86;14251 B10752.87;14428 B10752.88;13887 B10752.9;14911 B10752.93;15061 B10752.11;15311 B10752.110;15460 B10752.105;15573 B10752.14;15641 B10752.15;15746 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-48973) 33554432, degreeTerms% "03359 1;03369 -1;06865 -1;10743 -1;08165 -1;11646 -1;10741 -1;14112 -1;11645 -1;14428 -1;13242 -1;14911 -1;14564 -1;15311 -1;14907 -1;15573 -1;15308 -1;15746 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03369 B10752.0;06865 B10752.89;08165 B10752.90;10741 B10752.82;11645 B10752.84;10743 B10752.91;11646 B10752.92;14112 B10752.86;14428 B10752.88;13242 B10752.2;14564 B10752.4;14907 B10752.6;15308 B10752.8;14911 B10752.93;15311 B10752.110;15573 B10752.14;15746 B10752.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (72185) 67108864, degreeTerms% "03359 1;03365 -1;06976 -1;10881 -1;08165 -1;11646 -1;10880 -1;14251 -1;11645 -1;14428 -1;13372 -1;15061 -1;14564 -1;15311 -1;15058 -1;15641 -1;15308 -1;15746 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03365 B10752.0;06976 B10752.94;08165 B10752.90;10880 B10752.101;11645 B10752.84;10881 B10752.95;11646 B10752.92;14251 B10752.87;14428 B10752.88;13372 B10752.3;14564 B10752.4;15058 B10752.104;15308 B10752.8;15061 B10752.11;15311 B10752.110;15641 B10752.15;15746 B10752.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-148735) 67108864, degreeTerms% "03359 1;03362 -1;08945 -1;13423 -1;10741 -1;14112 -1;10880 -1;14251 -1;11645 -1;14428 -1;13883 -1;15460 -1;14907 -1;15573 -1;15058 -1;15641 -1;15308 -1;15746 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03362 B10752.0;08945 B10752.81;10741 B10752.82;10880 B10752.101;11645 B10752.84;13423 B10752.102;14112 B10752.86;14251 B10752.87;14428 B10752.88;13883 B10752.5;14907 B10752.6;15058 B10752.104;15308 B10752.8;15460 B10752.105;15573 B10752.14;15641 B10752.15;15746 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-98579) 16777216, degreeTerms% "03359 1;03360 -1;12110 -1;13887 -1;13242 -1;14911 -1;13372 -1;15061 -1;14564 -1;15311 -1;13883 -1;15460 -1;14907 -1;15573 -1;15058 -1;15641 -1;15308 -1;15746 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03360 B10752.0;12110 B10752.1;13242 B10752.2;13372 B10752.3;14564 B10752.4;13883 B10752.5;14907 B10752.6;15058 B10752.104;15308 B10752.8;13887 B10752.9;14911 B10752.93;15061 B10752.11;15311 B10752.110;15460 B10752.105;15573 B10752.14;15641 B10752.15;15746 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3119) 16777216, degreeTerms% "08942 1;08948 -1;17828 -1;19666 -1;19679 -1;21000 -1;22855 -1;26911 -1;26925 -1;30832 -1;23085 -1;27126 -1;27139 -1;31103 -1;30672 -1;36914 -1;36926 -1;37984 -1;32560 -1;32788 -1;32825 -1;33888 -1;38198 -1;38762 -1;38774 -1;39810 -1;38412 -1;39054 -1;39067 -1;39871 -1;39982 -1;40160 -1;40170 -1;40319 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08948 B10752.17;17828 B10752.18;19666 B10752.19;19679 B10752.20;21000 B10752.21;22855 B10752.22;26911 B10752.23;26925 B10752.24;30832 B10752.25;23085 B10752.26;27126 B10752.27;27139 B10752.28;31103 B10752.29;30672 B10752.30;36914 B10752.31;36926 B10752.32;37984 B10752.33;32560 B10752.34;32788 B10752.35;32825 B10752.36;33888 B10752.37;38198 B10752.38;38762 B10752.107;38774 B10752.40;39810 B10752.109;38412 B10752.42;39054 B10752.43;39067 B10752.44;39871 B10752.45;39982 B10752.46;40160 B10752.47;40170 B10752.48;40319 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-164725) 33554432, degreeTerms% "08942 1;08947 -1;18559 -1;19666 -1;20392 -1;21000 -1;26462 -1;26911 -1;28966 -1;30832 -1;26779 -1;27126 -1;30945 -1;31103 -1;36820 -1;36914 -1;37930 -1;37984 -1;28721 -1;32788 -1;29952 -1;33888 -1;37141 -1;38762 -1;37519 -1;39810 -1;38963 -1;39054 -1;39834 -1;39871 -1;40055 -1;40160 -1;40243 -1;40319 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08947 B10752.17;18559 B10752.51;19666 B10752.19;20392 B10752.52;21000 B10752.21;26462 B10752.97;26911 B10752.23;28966 B10752.54;30832 B10752.25;26779 B10752.55;27126 B10752.27;30945 B10752.56;31103 B10752.29;36820 B10752.98;36914 B10752.31;37930 B10752.58;37984 B10752.33;28721 B10752.59;32788 B10752.35;29952 B10752.60;33888 B10752.37;37141 B10752.61;38762 B10752.107;37519 B10752.62;39810 B10752.109;38963 B10752.63;39054 B10752.43;39834 B10752.64;39871 B10752.45;40055 B10752.65;40160 B10752.47;40243 B10752.66;40319 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-478563) 67108864, degreeTerms% "08942 1;08946 -1;18600 -1;19679 -1;20392 -1;21000 -1;26473 -1;26925 -1;28966 -1;30832 -1;26793 -1;27139 -1;30945 -1;31103 -1;36832 -1;36926 -1;37930 -1;37984 -1;28755 -1;32825 -1;29952 -1;33888 -1;37178 -1;38774 -1;37519 -1;39810 -1;38976 -1;39067 -1;39834 -1;39871 -1;40065 -1;40170 -1;40243 -1;40319 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08946 B10752.17;18600 B10752.99;19679 B10752.20;20392 B10752.52;21000 B10752.21;26473 B10752.68;26925 B10752.24;28966 B10752.54;30832 B10752.25;26793 B10752.76;27139 B10752.28;30945 B10752.56;31103 B10752.29;36832 B10752.70;36926 B10752.32;37930 B10752.58;37984 B10752.33;28755 B10752.80;32825 B10752.36;29952 B10752.60;33888 B10752.37;37178 B10752.72;38774 B10752.40;37519 B10752.62;39810 B10752.109;38976 B10752.78;39067 B10752.44;39834 B10752.64;39871 B10752.45;40065 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (110921) 67108864, degreeTerms% "08942 1;08945 -1;22508 -1;22855 -1;26462 -1;26911 -1;26473 -1;26925 -1;28966 -1;30832 -1;30335 -1;30672 -1;36820 -1;36914 -1;36832 -1;36926 -1;37930 -1;37984 -1;37016 -1;38198 -1;37141 -1;38762 -1;37178 -1;38774 -1;37519 -1;39810 -1;39921 -1;39982 -1;40055 -1;40160 -1;40065 -1;40170 -1;40243 -1;40319 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08945 B10752.17;22508 B10752.67;22855 B10752.22;26462 B10752.97;26911 B10752.23;26473 B10752.68;26925 B10752.24;28966 B10752.54;30832 B10752.25;30335 B10752.69;30672 B10752.30;36820 B10752.98;36914 B10752.31;36832 B10752.70;36926 B10752.32;37930 B10752.58;37984 B10752.33;37016 B10752.71;38198 B10752.38;37141 B10752.61;38762 B10752.107;37178 B10752.72;38774 B10752.40;37519 B10752.62;39810 B10752.109;39921 B10752.73;39982 B10752.46;40055 B10752.65;40160 B10752.47;40065 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-45895) 2097152, degreeTerms% "08942 1;08944 -1;22586 -1;23085 -1;26779 -1;27126 -1;26793 -1;27139 -1;30945 -1;31103 -1;30335 -1;30672 -1;36820 -1;36914 -1;36832 -1;36926 -1;37930 -1;37984 -1;38361 -1;38412 -1;38963 -1;39054 -1;38976 -1;39067 -1;39834 -1;39871 -1;39921 -1;39982 -1;40055 -1;40160 -1;40065 -1;40170 -1;40243 -1;40319 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08944 B10752.17;22586 B10752.75;23085 B10752.26;26779 B10752.55;27126 B10752.27;26793 B10752.76;27139 B10752.28;30945 B10752.56;31103 B10752.29;30335 B10752.69;30672 B10752.30;36820 B10752.98;36914 B10752.31;36832 B10752.70;36926 B10752.32;37930 B10752.58;37984 B10752.33;38361 B10752.77;38412 B10752.42;38963 B10752.63;39054 B10752.43;38976 B10752.78;39067 B10752.44;39834 B10752.64;39871 B10752.45;39921 B10752.73;39982 B10752.46;40055 B10752.65;40160 B10752.47;40065 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (38427) 67108864, degreeTerms% "08942 1;08943 -1;28109 -1;32560 -1;28721 -1;32788 -1;28755 -1;32825 -1;29952 -1;33888 -1;37016 -1;38198 -1;37141 -1;38762 -1;37178 -1;38774 -1;37519 -1;39810 -1;38361 -1;38412 -1;38963 -1;39054 -1;38976 -1;39067 -1;39834 -1;39871 -1;39921 -1;39982 -1;40055 -1;40160 -1;40065 -1;40170 -1;40243 -1;40319 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08943 B10752.17;28109 B10752.79;32560 B10752.34;28721 B10752.59;32788 B10752.35;28755 B10752.80;32825 B10752.36;29952 B10752.60;33888 B10752.37;37016 B10752.71;38198 B10752.38;37141 B10752.61;38762 B10752.107;37178 B10752.72;38774 B10752.40;37519 B10752.62;39810 B10752.109;38361 B10752.77;38412 B10752.42;38963 B10752.63;39054 B10752.43;38976 B10752.78;39067 B10752.44;39834 B10752.64;39871 B10752.45;39921 B10752.73;39982 B10752.46;40055 B10752.65;40160 B10752.47;40065 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-291895) 33554432, degreeTerms% "03378 1;03381 -1;08955 -1;10750 -1;10888 -1;11652 -1;13430 -1;14126 -1;14258 -1;14434 -1;13859 -1;14897 -1;15054 -1;15304 -1;15467 -1;15579 -1;15648 -1;15752 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03381 B10752.0;08955 B10752.81;10750 B10752.82;10888 B10752.101;11652 B10752.84;13430 B10752.102;14126 B10752.86;14258 B10752.87;14434 B10752.88;13859 B10752.5;14897 B10752.6;15054 B10752.104;15304 B10752.8;15467 B10752.105;15579 B10752.14;15648 B10752.15;15752 B10752.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-208021) 67108864, degreeTerms% "03378 1;03390 -1;06872 -1;10750 -1;08172 -1;11652 -1;10802 -1;14126 -1;11696 -1;14434 -1;13154 -1;14897 -1;14560 -1;15304 -1;14968 -1;15579 -1;15367 -1;15752 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03390 B10752.0;06872 B10752.89;08172 B10752.90;10750 B10752.82;11652 B10752.84;10802 B10752.91;11696 B10752.92;14126 B10752.86;14434 B10752.88;13154 B10752.2;14560 B10752.111;14897 B10752.6;15304 B10752.8;14968 B10752.93;15367 B10752.110;15579 B10752.14;15752 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-28295) 67108864, degreeTerms% "03378 1;03385 -1;06983 -1;10888 -1;08172 -1;11652 -1;10901 -1;14258 -1;11696 -1;14434 -1;13334 -1;15054 -1;14560 -1;15304 -1;15077 -1;15648 -1;15367 -1;15752 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03385 B10752.0;06983 B10752.94;08172 B10752.90;10888 B10752.101;11652 B10752.84;10901 B10752.95;11696 B10752.92;14258 B10752.87;14434 B10752.88;13334 B10752.3;14560 B10752.111;15054 B10752.104;15304 B10752.8;15077 B10752.11;15367 B10752.110;15648 B10752.15;15752 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-268915) 67108864, degreeTerms% "03378 1;03380 -1;09058 -1;13430 -1;10802 -1;14126 -1;10901 -1;14258 -1;11696 -1;14434 -1;13994 -1;15467 -1;14968 -1;15579 -1;15077 -1;15648 -1;15367 -1;15752 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03380 B10752.0;09058 B10752.96;10802 B10752.91;10901 B10752.95;11696 B10752.92;13430 B10752.102;14126 B10752.86;14258 B10752.87;14434 B10752.88;13994 B10752.9;14968 B10752.93;15077 B10752.11;15367 B10752.110;15467 B10752.105;15579 B10752.14;15648 B10752.15;15752 B10752.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-220553) 33554432, degreeTerms% "03378 1;03379 -1;12045 -1;13859 -1;13154 -1;14897 -1;13334 -1;15054 -1;14560 -1;15304 -1;13994 -1;15467 -1;14968 -1;15579 -1;15077 -1;15648 -1;15367 -1;15752 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03379 B10752.0;12045 B10752.1;13154 B10752.2;13334 B10752.3;14560 B10752.111;13859 B10752.5;14897 B10752.6;15054 B10752.104;15304 B10752.8;13994 B10752.9;14968 B10752.93;15077 B10752.11;15367 B10752.110;15467 B10752.105;15579 B10752.14;15648 B10752.15;15752 B10752.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (62251) 16777216, degreeTerms% "08949 1;08955 -1;17829 -1;19667 -1;19680 -1;21001 -1;22859 -1;26913 -1;26926 -1;30833 -1;23081 -1;27124 -1;27138 -1;31102 -1;30675 -1;36915 -1;36927 -1;37985 -1;32561 -1;32789 -1;32826 -1;33889 -1;38199 -1;38763 -1;38775 -1;39811 -1;38411 -1;39053 -1;39066 -1;39870 -1;39983 -1;40161 -1;40171 -1;40320 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08955 B10752.17;17829 B10752.18;19667 B10752.19;19680 B10752.20;21001 B10752.21;22859 B10752.22;26913 B10752.23;26926 B10752.24;30833 B10752.25;23081 B10752.26;27124 B10752.27;27138 B10752.28;31102 B10752.29;30675 B10752.30;36915 B10752.31;36927 B10752.32;37985 B10752.33;32561 B10752.34;32789 B10752.35;32826 B10752.36;33889 B10752.37;38199 B10752.38;38763 B10752.107;38775 B10752.40;39811 B10752.109;38411 B10752.42;39053 B10752.43;39066 B10752.44;39870 B10752.45;39983 B10752.46;40161 B10752.47;40171 B10752.48;40320 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-647183) 67108864, degreeTerms% "08949 1;08954 -1;18560 -1;19667 -1;20393 -1;21001 -1;26463 -1;26913 -1;28968 -1;30833 -1;26777 -1;27124 -1;30944 -1;31102 -1;36821 -1;36915 -1;37931 -1;37985 -1;28723 -1;32789 -1;29953 -1;33889 -1;37142 -1;38763 -1;37520 -1;39811 -1;38962 -1;39053 -1;39833 -1;39870 -1;40056 -1;40161 -1;40244 -1;40320 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08954 B10752.17;18560 B10752.51;19667 B10752.19;20393 B10752.52;21001 B10752.21;26463 B10752.97;26913 B10752.23;28968 B10752.54;30833 B10752.25;26777 B10752.55;27124 B10752.27;30944 B10752.56;31102 B10752.29;36821 B10752.98;36915 B10752.31;37931 B10752.58;37985 B10752.33;28723 B10752.59;32789 B10752.35;29953 B10752.60;33889 B10752.37;37142 B10752.61;38763 B10752.107;37520 B10752.62;39811 B10752.109;38962 B10752.63;39053 B10752.43;39833 B10752.64;39870 B10752.45;40056 B10752.65;40161 B10752.47;40244 B10752.66;40320 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-437121) 67108864, degreeTerms% "08949 1;08953 -1;18601 -1;19680 -1;20393 -1;21001 -1;26474 -1;26926 -1;28968 -1;30833 -1;26791 -1;27138 -1;30944 -1;31102 -1;36833 -1;36927 -1;37931 -1;37985 -1;28756 -1;32826 -1;29953 -1;33889 -1;37179 -1;38775 -1;37520 -1;39811 -1;38975 -1;39066 -1;39833 -1;39870 -1;40066 -1;40171 -1;40244 -1;40320 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08953 B10752.17;18601 B10752.99;19680 B10752.20;20393 B10752.52;21001 B10752.21;26474 B10752.68;26926 B10752.24;28968 B10752.54;30833 B10752.25;26791 B10752.76;27138 B10752.28;30944 B10752.56;31102 B10752.29;36833 B10752.70;36927 B10752.32;37931 B10752.58;37985 B10752.33;28756 B10752.80;32826 B10752.36;29953 B10752.60;33889 B10752.37;37179 B10752.72;38775 B10752.40;37520 B10752.62;39811 B10752.109;38975 B10752.78;39066 B10752.44;39833 B10752.64;39870 B10752.45;40066 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (248233) 67108864, degreeTerms% "08949 1;08952 -1;22512 -1;22859 -1;26463 -1;26913 -1;26474 -1;26926 -1;28968 -1;30833 -1;30338 -1;30675 -1;36821 -1;36915 -1;36833 -1;36927 -1;37931 -1;37985 -1;37017 -1;38199 -1;37142 -1;38763 -1;37179 -1;38775 -1;37520 -1;39811 -1;39922 -1;39983 -1;40056 -1;40161 -1;40066 -1;40171 -1;40244 -1;40320 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08952 B10752.17;22512 B10752.67;22859 B10752.22;26463 B10752.97;26913 B10752.23;26474 B10752.68;26926 B10752.24;28968 B10752.54;30833 B10752.25;30338 B10752.69;30675 B10752.30;36821 B10752.98;36915 B10752.31;36833 B10752.70;36927 B10752.32;37931 B10752.58;37985 B10752.33;37017 B10752.71;38199 B10752.38;37142 B10752.61;38763 B10752.107;37179 B10752.72;38775 B10752.40;37520 B10752.62;39811 B10752.109;39922 B10752.73;39983 B10752.46;40056 B10752.65;40161 B10752.47;40066 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (163585) 67108864, degreeTerms% "08949 1;08951 -1;22582 -1;23081 -1;26777 -1;27124 -1;26791 -1;27138 -1;30944 -1;31102 -1;30338 -1;30675 -1;36821 -1;36915 -1;36833 -1;36927 -1;37931 -1;37985 -1;38360 -1;38411 -1;38962 -1;39053 -1;38975 -1;39066 -1;39833 -1;39870 -1;39922 -1;39983 -1;40056 -1;40161 -1;40066 -1;40171 -1;40244 -1;40320 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08951 B10752.17;22582 B10752.75;23081 B10752.26;26777 B10752.55;27124 B10752.27;26791 B10752.76;27138 B10752.28;30944 B10752.56;31102 B10752.29;30338 B10752.69;30675 B10752.30;36821 B10752.98;36915 B10752.31;36833 B10752.70;36927 B10752.32;37931 B10752.58;37985 B10752.33;38360 B10752.77;38411 B10752.42;38962 B10752.63;39053 B10752.43;38975 B10752.78;39066 B10752.44;39833 B10752.64;39870 B10752.45;39922 B10752.73;39983 B10752.46;40056 B10752.65;40161 B10752.47;40066 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-52737) 8388608, degreeTerms% "08949 1;08950 -1;28110 -1;32561 -1;28723 -1;32789 -1;28756 -1;32826 -1;29953 -1;33889 -1;37017 -1;38199 -1;37142 -1;38763 -1;37179 -1;38775 -1;37520 -1;39811 -1;38360 -1;38411 -1;38962 -1;39053 -1;38975 -1;39066 -1;39833 -1;39870 -1;39922 -1;39983 -1;40056 -1;40161 -1;40066 -1;40171 -1;40244 -1;40320 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08950 B10752.17;28110 B10752.79;32561 B10752.34;28723 B10752.59;32789 B10752.35;28756 B10752.80;32826 B10752.36;29953 B10752.60;33889 B10752.37;37017 B10752.71;38199 B10752.38;37142 B10752.61;38763 B10752.107;37179 B10752.72;38775 B10752.40;37520 B10752.62;39811 B10752.109;38360 B10752.77;38411 B10752.42;38962 B10752.63;39053 B10752.43;38975 B10752.78;39066 B10752.44;39833 B10752.64;39870 B10752.45;39922 B10752.73;39983 B10752.46;40056 B10752.65;40161 B10752.47;40066 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1351153) 33554432, degreeTerms% "03412 1;03414 -1;08962 -1;10785 -1;10809 -1;11664 -1;13435 -1;14140 -1;14139 -1;14445 -1;13894 -1;14946 -1;15024 -1;15335 -1;15473 -1;15592 -1;15591 -1;15763 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03414 B10752.0;08962 B10752.112;10809 B10752.106;10785 B10752.113;11664 B10752.114;13435 B10752.102;14139 B10752.86;14140 B10752.115;14445 B10752.88;13894 B10752.116;15024 B10752.10;14946 B10752.117;15335 B10752.118;15473 B10752.105;15591 B10752.14;15592 B10752.119;15763 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4038711) 67108864, degreeTerms% "03412 1;03418 -1;06893 -1;10785 -1;08182 -1;11664 -1;10808 -1;14140 -1;11663 -1;14445 -1;13277 -1;14946 -1;14578 -1;15335 -1;15022 -1;15592 -1;15332 -1;15763 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03418 B10752.0;06893 B10752.120;08182 B10752.90;10808 B10752.101;11663 B10752.84;10785 B10752.113;11664 B10752.114;14140 B10752.115;14445 B10752.88;13277 B10752.121;14578 B10752.4;15022 B10752.104;15332 B10752.8;14946 B10752.117;15335 B10752.118;15592 B10752.119;15763 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1307689) 67108864, degreeTerms% "03412 1;03419 -1;06892 -1;10809 -1;08182 -1;11664 -1;10783 -1;14139 -1;11663 -1;14445 -1;13276 -1;15024 -1;14578 -1;15335 -1;14942 -1;15591 -1;15332 -1;15763 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03419 B10752.122;06892 B10752.89;08182 B10752.90;10783 B10752.82;11663 B10752.84;10809 B10752.106;11664 B10752.114;14139 B10752.86;14445 B10752.88;13276 B10752.2;14578 B10752.4;14942 B10752.6;15332 B10752.8;15024 B10752.10;15335 B10752.118;15591 B10752.14;15763 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-689171) 67108864, degreeTerms% "03412 1;03415 -1;08959 -1;13435 -1;10808 -1;14140 -1;10783 -1;14139 -1;11663 -1;14445 -1;13890 -1;15473 -1;15022 -1;15592 -1;14942 -1;15591 -1;15332 -1;15763 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03415 B10752.0;08959 B10752.81;10783 B10752.82;10808 B10752.101;11663 B10752.84;13435 B10752.102;14139 B10752.86;14140 B10752.115;14445 B10752.88;13890 B10752.5;14942 B10752.6;15022 B10752.104;15332 B10752.8;15473 B10752.105;15591 B10752.14;15592 B10752.119;15763 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1089675) 67108864, degreeTerms% "03412 1;03413 -1;12122 -1;13894 -1;13277 -1;14946 -1;13276 -1;15024 -1;14578 -1;15335 -1;13890 -1;15473 -1;15022 -1;15592 -1;14942 -1;15591 -1;15332 -1;15763 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03413 B10752.0;12122 B10752.1;13276 B10752.2;13277 B10752.121;14578 B10752.4;13890 B10752.5;14942 B10752.6;15022 B10752.104;15332 B10752.8;13894 B10752.116;15024 B10752.10;14946 B10752.117;15335 B10752.118;15473 B10752.105;15591 B10752.14;15592 B10752.119;15763 B10752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-724193) 33554432, degreeTerms% "08956 1;08962 -1;17830 -1;19669 -1;19676 -1;21002 -1;22856 -1;26914 -1;26922 -1;30834 -1;23086 -1;27128 -1;27137 -1;31106 -1;30673 -1;36916 -1;36924 -1;37987 -1;32563 -1;32791 -1;32809 -1;33892 -1;38200 -1;38764 -1;38772 -1;39813 -1;38414 -1;39056 -1;39065 -1;39873 -1;39984 -1;40162 -1;40168 -1;40321 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08962 B10752.17;17830 B10752.18;19669 B10752.19;19676 B10752.20;21002 B10752.21;22856 B10752.22;26914 B10752.23;26922 B10752.24;30834 B10752.25;23086 B10752.26;27128 B10752.27;27137 B10752.28;31106 B10752.29;30673 B10752.30;36916 B10752.31;36924 B10752.32;37987 B10752.33;32563 B10752.34;32791 B10752.35;32809 B10752.36;33892 B10752.37;38200 B10752.38;38764 B10752.107;38772 B10752.40;39813 B10752.109;38414 B10752.42;39056 B10752.43;39065 B10752.44;39873 B10752.45;39984 B10752.46;40162 B10752.47;40168 B10752.48;40321 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1014877) 67108864, degreeTerms% "08956 1;08961 -1;18565 -1;19669 -1;20395 -1;21002 -1;26464 -1;26914 -1;28970 -1;30834 -1;26783 -1;27128 -1;30947 -1;31106 -1;36822 -1;36916 -1;37933 -1;37987 -1;28725 -1;32791 -1;29956 -1;33892 -1;37144 -1;38764 -1;37523 -1;39813 -1;38965 -1;39056 -1;39836 -1;39873 -1;40057 -1;40162 -1;40245 -1;40321 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08961 B10752.17;18565 B10752.51;19669 B10752.19;20395 B10752.52;21002 B10752.21;26464 B10752.53;26914 B10752.23;28970 B10752.54;30834 B10752.25;26783 B10752.55;27128 B10752.27;30947 B10752.56;31106 B10752.29;36822 B10752.57;36916 B10752.31;37933 B10752.58;37987 B10752.33;28725 B10752.59;32791 B10752.35;29956 B10752.60;33892 B10752.37;37144 B10752.61;38764 B10752.107;37523 B10752.62;39813 B10752.109;38965 B10752.63;39056 B10752.43;39836 B10752.64;39873 B10752.45;40057 B10752.65;40162 B10752.47;40245 B10752.66;40321 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10800
end
