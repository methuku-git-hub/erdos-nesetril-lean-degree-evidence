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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16320
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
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
namespace EN.Certificate.ReplayDegreeRows.Rows16320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-641519) 33554432, degreeTerms% "14102 1;14106 -1;26905 -1;29569 -1;31877 -1;34300 -1;33886 -1;36094 -1;39861 -1;40276 -1;38760 -1;39710 -1;40155 -1;40769 -1;44239 -1;44527 -1;44642 -1;44725 -1;39605 -1;41728 -1;45347 -1;45561 -1;42399 -1;43018 -1;46256 -1;46332 -1;46465 -1;46523 -1;46675 -1;46796 -1;46895 -1;46983 -1;47060 -1;47122 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14106 B16320.0;26905 B16320.1;29569 B16320.2;31877 B16320.3;34300 B16320.4;33886 B16320.5;36094 B16320.6;39861 B16320.7;40276 B16320.8;38760 B16320.9;39710 B16320.10;40155 B16320.11;40769 B16320.12;44239 B16320.13;44527 B16320.14;44642 B16320.15;44725 B16320.16;39605 B16320.17;41728 B16320.18;45347 B16320.19;45561 B16320.20;42399 B16320.21;43018 B16320.22;46256 B16320.23;46332 B16320.24;46465 B16320.25;46523 B16320.26;46675 B16320.27;46796 B16320.28;46895 B16320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-372395) 16777216, degreeTerms% "14102 1;14105 -1;26962 -1;29594 -1;31882 -1;34313 -1;33886 -1;36094 -1;39861 -1;40276 -1;38776 -1;39735 -1;40172 -1;40788 -1;44239 -1;44527 -1;44642 -1;44725 -1;39681 -1;41742 -1;45356 -1;45576 -1;42399 -1;43018 -1;46256 -1;46332 -1;46483 -1;46531 -1;46702 -1;46805 -1;46895 -1;46983 -1;47060 -1;47122 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14105 B16320.0;26962 B16320.33;29594 B16320.34;31882 B16320.35;34313 B16320.36;33886 B16320.5;36094 B16320.6;39861 B16320.7;40276 B16320.8;38776 B16320.37;39735 B16320.38;40172 B16320.39;40788 B16320.40;44239 B16320.13;44527 B16320.14;44642 B16320.15;44725 B16320.16;39681 B16320.41;41742 B16320.42;45356 B16320.43;45576 B16320.44;42399 B16320.21;43018 B16320.22;46256 B16320.23;46332 B16320.24;46483 B16320.45;46531 B16320.46;46702 B16320.47;46805 B16320.48;46895 B16320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1410855) 67108864, degreeTerms% "14102 1;14104 -1;30809 -1;31602 -1;31972 -1;34542 -1;38760 -1;39710 -1;40155 -1;40769 -1;38776 -1;39735 -1;40172 -1;40788 -1;44239 -1;44527 -1;44642 -1;44725 -1;44391 -1;45706 -1;45833 -1;45989 -1;46465 -1;46523 -1;46675 -1;46796 -1;46483 -1;46531 -1;46702 -1;46805 -1;46895 -1;46983 -1;47060 -1;47122 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14104 B16320.0;30809 B16320.49;31602 B16320.50;31972 B16320.51;34542 B16320.52;38760 B16320.9;39710 B16320.10;40155 B16320.11;40769 B16320.12;38776 B16320.37;39735 B16320.38;40172 B16320.39;40788 B16320.40;44239 B16320.13;44527 B16320.14;44642 B16320.15;44725 B16320.16;44391 B16320.53;45706 B16320.54;45833 B16320.55;45989 B16320.56;46465 B16320.25;46523 B16320.26;46675 B16320.27;46796 B16320.28;46483 B16320.45;46531 B16320.46;46702 B16320.47;46805 B16320.48;46895 B16320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-369607) 16777216, degreeTerms% "14102 1;14103 -1;37897 -1;38671 -1;44020 -1;45030 -1;39605 -1;41728 -1;45347 -1;45561 -1;39681 -1;41742 -1;45356 -1;45576 -1;42399 -1;43018 -1;46256 -1;46332 -1;44391 -1;45706 -1;45833 -1;45989 -1;46465 -1;46523 -1;46675 -1;46796 -1;46483 -1;46531 -1;46702 -1;46805 -1;46895 -1;46983 -1;47060 -1;47122 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14103 B16320.0;37897 B16320.57;38671 B16320.58;44020 B16320.59;45030 B16320.60;39605 B16320.17;41728 B16320.18;45347 B16320.19;45561 B16320.20;39681 B16320.41;41742 B16320.42;45356 B16320.43;45576 B16320.44;42399 B16320.21;43018 B16320.22;46256 B16320.23;46332 B16320.24;44391 B16320.53;45706 B16320.54;45833 B16320.55;45989 B16320.56;46465 B16320.25;46523 B16320.26;46675 B16320.27;46796 B16320.28;46483 B16320.45;46531 B16320.46;46702 B16320.47;46805 B16320.48;46895 B16320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1725559) 67108864, degreeTerms% "14109 1;14114 -1;23128 -1;24062 -1;29571 -2;34301 -2;36095 -1;40277 -1;31603 -1;34543 -1;39712 -2;40771 -2;44528 -1;44726 -1;38672 -1;45031 -1;41729 -2;45562 -2;43019 -1;46333 -1;45707 -1;45990 -1;46524 -2;46797 -2;46984 -1;47123 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14114 B16320.0;23128 B16320.61;24062 B16320.62;29571 B16320.2;34301 B16320.4;29571 B16320.34;34301 B16320.36;36095 B16320.6;40277 B16320.8;31603 B16320.50;34543 B16320.52;39712 B16320.10;40771 B16320.12;39712 B16320.38;40771 B16320.40;44528 B16320.14;44726 B16320.16;38672 B16320.58;45031 B16320.60;41729 B16320.18;45562 B16320.20;41729 B16320.42;45562 B16320.44;43019 B16320.22;46333 B16320.24;45707 B16320.54;45990 B16320.56;46524 B16320.63;46797 B16320.64;46524 B16320.46;46797 B16320.48;46984 B16320.30;47123 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1025367) 67108864, degreeTerms% "14109 1;14113 -1;23404 -1;24062 -1;31878 -2;34301 -2;39862 -1;40277 -1;31973 -1;34543 -1;40157 -2;40771 -2;44643 -1;44726 -1;44021 -1;45031 -1;45348 -2;45562 -2;46257 -1;46333 -1;45834 -1;45990 -1;46677 -2;46797 -2;47061 -1;47123 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14113 B16320.0;23404 B16320.65;24062 B16320.62;31878 B16320.3;34301 B16320.4;31878 B16320.35;34301 B16320.36;39862 B16320.7;40277 B16320.8;31973 B16320.51;34543 B16320.52;40157 B16320.11;40771 B16320.12;40157 B16320.39;40771 B16320.40;44643 B16320.15;44726 B16320.16;44021 B16320.59;45031 B16320.60;45348 B16320.19;45562 B16320.20;45348 B16320.43;45562 B16320.44;46257 B16320.23;46333 B16320.24;45834 B16320.55;45990 B16320.56;46677 B16320.27;46797 B16320.64;46677 B16320.47;46797 B16320.48;47061 B16320.31;47123 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-318613) 16777216, degreeTerms% "14109 1;14112 -1;26911 -1;29571 -1;31878 -1;34301 -1;33890 -1;36095 -1;39862 -1;40277 -1;38762 -1;39712 -1;40157 -1;40771 -1;44240 -1;44528 -1;44643 -1;44726 -1;39613 -1;41729 -1;45348 -1;45562 -1;42403 -1;43019 -1;46257 -1;46333 -1;46467 -1;46524 -1;46677 -1;46797 -1;46896 -1;46984 -1;47061 -1;47123 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14112 B16320.66;26911 B16320.1;29571 B16320.2;31878 B16320.3;34301 B16320.4;33890 B16320.5;36095 B16320.6;39862 B16320.7;40277 B16320.8;38762 B16320.9;39712 B16320.10;40157 B16320.11;40771 B16320.12;44240 B16320.13;44528 B16320.14;44643 B16320.15;44726 B16320.16;39613 B16320.17;41729 B16320.18;45348 B16320.19;45562 B16320.20;42403 B16320.21;43019 B16320.22;46257 B16320.23;46333 B16320.24;46467 B16320.25;46524 B16320.63;46677 B16320.27;46797 B16320.64;46896 B16320.29;46984 B16320.30;47061 B16320.31;47123 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-318613) 16777216, degreeTerms% "14109 1;14112 -1;26911 -1;29571 -1;31878 -1;34301 -1;33890 -1;36095 -1;39862 -1;40277 -1;38762 -1;39712 -1;40157 -1;40771 -1;44240 -1;44528 -1;44643 -1;44726 -1;39613 -1;41729 -1;45348 -1;45562 -1;42403 -1;43019 -1;46257 -1;46333 -1;46467 -1;46524 -1;46677 -1;46797 -1;46896 -1;46984 -1;47061 -1;47123 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1931407) 67108864, degreeTerms% "14109 1;14111 -1;30810 -1;31603 -1;31973 -1;34543 -1;38762 -2;39712 -2;40157 -2;40771 -2;44240 -1;44528 -1;44643 -1;44726 -1;44392 -1;45707 -1;45834 -1;45990 -1;46467 -2;46524 -2;46677 -2;46797 -2;46896 -1;46984 -1;47061 -1;47123 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14111 B16320.0;30810 B16320.49;31603 B16320.50;31973 B16320.51;34543 B16320.52;38762 B16320.9;39712 B16320.10;40157 B16320.11;40771 B16320.12;38762 B16320.37;39712 B16320.38;40157 B16320.39;40771 B16320.40;44240 B16320.13;44528 B16320.14;44643 B16320.15;44726 B16320.16;44392 B16320.53;45707 B16320.54;45834 B16320.55;45990 B16320.56;46467 B16320.25;46524 B16320.63;46677 B16320.27;46797 B16320.64;46467 B16320.45;46524 B16320.46;46677 B16320.47;46797 B16320.48;46896 B16320.29;46984 B16320.30;47061 B16320.31;47123 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1121439) 67108864, degreeTerms% "14109 1;14110 -1;37898 -1;38672 -1;44021 -1;45031 -1;39613 -2;41729 -2;45348 -2;45562 -2;42403 -1;43019 -1;46257 -1;46333 -1;44392 -1;45707 -1;45834 -1;45990 -1;46467 -2;46524 -2;46677 -2;46797 -2;46896 -1;46984 -1;47061 -1;47123 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14110 B16320.0;37898 B16320.57;38672 B16320.58;44021 B16320.59;45031 B16320.60;39613 B16320.17;41729 B16320.18;45348 B16320.19;45562 B16320.20;39613 B16320.41;41729 B16320.42;45348 B16320.43;45562 B16320.44;42403 B16320.21;43019 B16320.22;46257 B16320.23;46333 B16320.24;44392 B16320.53;45707 B16320.54;45834 B16320.55;45990 B16320.56;46467 B16320.25;46524 B16320.63;46677 B16320.27;46797 B16320.64;46467 B16320.45;46524 B16320.46;46677 B16320.47;46797 B16320.48;46896 B16320.29;46984 B16320.30;47061 B16320.31;47123 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1001469) 67108864, degreeTerms% "14115 1;14121 -1;23129 -1;24063 -1;29572 -1;34302 -1;29595 -1;34314 -1;36098 -1;40279 -1;31594 -1;34533 -1;39711 -1;40770 -1;39724 -1;40780 -1;44529 -1;44727 -1;38674 -1;45032 -1;41733 -1;45566 -1;41746 -1;45579 -1;43022 -1;46336 -1;45689 -1;45980 -1;46524 -1;46797 -1;46532 -1;46806 -1;46985 -1;47124 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14121 B16320.0;23129 B16320.61;24063 B16320.62;29572 B16320.2;34302 B16320.4;29595 B16320.34;34314 B16320.36;36098 B16320.6;40279 B16320.8;31594 B16320.67;34533 B16320.52;39711 B16320.10;40770 B16320.12;39724 B16320.38;40780 B16320.40;44529 B16320.14;44727 B16320.16;38674 B16320.58;45032 B16320.60;41733 B16320.18;45566 B16320.20;41746 B16320.42;45579 B16320.44;43022 B16320.22;46336 B16320.24;45689 B16320.68;45980 B16320.56;46524 B16320.26;46797 B16320.28;46532 B16320.69;46806 B16320.70;46985 B16320.30;47124 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1314013) 67108864, degreeTerms% "14115 1;14120 -1;23405 -1;24063 -1;31879 -1;34302 -1;31883 -1;34314 -1;39863 -1;40279 -1;31967 -1;34533 -1;40156 -1;40770 -1;40165 -1;40780 -1;44644 -1;44727 -1;44022 -1;45032 -1;45351 -1;45566 -1;45359 -1;45579 -1;46260 -1;46336 -1;45824 -1;45980 -1;46676 -1;46797 -1;46690 -1;46806 -1;47062 -1;47124 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14120 B16320.0;23405 B16320.65;24063 B16320.62;31879 B16320.3;34302 B16320.4;31883 B16320.35;34314 B16320.36;39863 B16320.7;40279 B16320.8;31967 B16320.51;34533 B16320.52;40156 B16320.11;40770 B16320.12;40165 B16320.39;40780 B16320.40;44644 B16320.15;44727 B16320.16;44022 B16320.59;45032 B16320.60;45351 B16320.19;45566 B16320.20;45359 B16320.43;45579 B16320.44;46260 B16320.23;46336 B16320.24;45824 B16320.55;45980 B16320.56;46676 B16320.27;46797 B16320.28;46690 B16320.47;46806 B16320.70;47062 B16320.31;47124 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1846297) 67108864, degreeTerms% "14115 1;14119 -1;26912 -1;29572 -1;31879 -1;34302 -1;33896 -1;36098 -1;39863 -1;40279 -1;38761 -1;39711 -1;40156 -1;40770 -1;44241 -1;44529 -1;44644 -1;44727 -1;39615 -1;41733 -1;45351 -1;45566 -1;42409 -1;43022 -1;46260 -1;46336 -1;46466 -1;46524 -1;46676 -1;46797 -1;46897 -1;46985 -1;47062 -1;47124 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14119 B16320.0;26912 B16320.1;29572 B16320.2;31879 B16320.3;34302 B16320.4;33896 B16320.5;36098 B16320.6;39863 B16320.7;40279 B16320.8;38761 B16320.9;39711 B16320.10;40156 B16320.11;40770 B16320.12;44241 B16320.13;44529 B16320.14;44644 B16320.15;44727 B16320.16;39615 B16320.17;41733 B16320.18;45351 B16320.19;45566 B16320.20;42409 B16320.21;43022 B16320.22;46260 B16320.23;46336 B16320.24;46466 B16320.25;46524 B16320.26;46676 B16320.27;46797 B16320.28;46897 B16320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1354955) 67108864, degreeTerms% "14115 1;14118 -1;26963 -1;29595 -1;31883 -1;34314 -1;33896 -1;36098 -1;39863 -1;40279 -1;38767 -1;39724 -1;40165 -1;40780 -1;44241 -1;44529 -1;44644 -1;44727 -1;39683 -1;41746 -1;45359 -1;45579 -1;42409 -1;43022 -1;46260 -1;46336 -1;46473 -1;46532 -1;46690 -1;46806 -1;46897 -1;46985 -1;47062 -1;47124 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14118 B16320.0;26963 B16320.33;29595 B16320.34;31883 B16320.35;34314 B16320.36;33896 B16320.5;36098 B16320.6;39863 B16320.7;40279 B16320.8;38767 B16320.37;39724 B16320.38;40165 B16320.39;40780 B16320.40;44241 B16320.13;44529 B16320.14;44644 B16320.15;44727 B16320.16;39683 B16320.41;41746 B16320.42;45359 B16320.43;45579 B16320.44;42409 B16320.21;43022 B16320.22;46260 B16320.23;46336 B16320.24;46473 B16320.45;46532 B16320.69;46690 B16320.47;46806 B16320.70;46897 B16320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1662605) 67108864, degreeTerms% "14115 1;14117 -1;30780 -1;31594 -1;31967 -1;34533 -1;38761 -1;39711 -1;40156 -1;40770 -1;38767 -1;39724 -1;40165 -1;40780 -1;44241 -1;44529 -1;44644 -1;44727 -1;44346 -1;45689 -1;45824 -1;45980 -1;46466 -1;46524 -1;46676 -1;46797 -1;46473 -1;46532 -1;46690 -1;46806 -1;46897 -1;46985 -1;47062 -1;47124 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14117 B16320.0;30780 B16320.49;31594 B16320.67;31967 B16320.51;34533 B16320.52;38761 B16320.9;39711 B16320.10;40156 B16320.11;40770 B16320.12;38767 B16320.37;39724 B16320.38;40165 B16320.39;40780 B16320.40;44241 B16320.13;44529 B16320.14;44644 B16320.15;44727 B16320.16;44346 B16320.53;45689 B16320.68;45824 B16320.55;45980 B16320.56;46466 B16320.25;46524 B16320.26;46676 B16320.27;46797 B16320.28;46473 B16320.45;46532 B16320.69;46690 B16320.47;46806 B16320.70;46897 B16320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-112155) 8388608, degreeTerms% "14115 1;14116 -1;37900 -1;38674 -1;44022 -1;45032 -1;39615 -1;41733 -1;45351 -1;45566 -1;39683 -1;41746 -1;45359 -1;45579 -1;42409 -1;43022 -1;46260 -1;46336 -1;44346 -1;45689 -1;45824 -1;45980 -1;46466 -1;46524 -1;46676 -1;46797 -1;46473 -1;46532 -1;46690 -1;46806 -1;46897 -1;46985 -1;47062 -1;47124 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14116 B16320.0;37900 B16320.57;38674 B16320.58;44022 B16320.59;45032 B16320.60;39615 B16320.17;41733 B16320.18;45351 B16320.19;45566 B16320.20;39683 B16320.41;41746 B16320.42;45359 B16320.43;45579 B16320.44;42409 B16320.21;43022 B16320.22;46260 B16320.23;46336 B16320.24;44346 B16320.53;45689 B16320.68;45824 B16320.55;45980 B16320.56;46466 B16320.25;46524 B16320.26;46676 B16320.27;46797 B16320.28;46473 B16320.45;46532 B16320.69;46690 B16320.47;46806 B16320.70;46897 B16320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120337) 8388608, degreeTerms% "14122 1;14128 -1;23130 -1;24064 -1;29573 -1;34304 -1;29596 -1;34316 -1;36097 -1;40280 -1;31604 -1;34545 -1;39714 -1;40772 -1;39737 -1;40790 -1;44530 -1;44728 -1;38662 -1;45021 -1;41730 -1;45565 -1;41743 -1;45578 -1;43020 -1;46335 -1;45698 -1;45991 -1;46525 -1;46798 -1;46533 -1;46807 -1;46986 -1;47125 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14128 B16320.0;23130 B16320.61;24064 B16320.62;29573 B16320.2;34304 B16320.4;29596 B16320.34;34316 B16320.36;36097 B16320.6;40280 B16320.8;31604 B16320.67;34545 B16320.52;39714 B16320.10;40772 B16320.12;39737 B16320.38;40790 B16320.40;44530 B16320.14;44728 B16320.16;38662 B16320.58;45021 B16320.60;41730 B16320.18;45565 B16320.20;41743 B16320.42;45578 B16320.44;43020 B16320.22;46335 B16320.24;45698 B16320.68;45991 B16320.56;46525 B16320.26;46798 B16320.28;46533 B16320.46;46807 B16320.48;46986 B16320.30;47125 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-585645) 33554432, degreeTerms% "14122 1;14127 -1;23406 -1;24064 -1;31880 -1;34304 -1;31884 -1;34316 -1;39864 -1;40280 -1;31974 -1;34545 -1;40158 -1;40772 -1;40173 -1;40790 -1;44645 -1;44728 -1;44011 -1;45021 -1;45350 -1;45565 -1;45358 -1;45578 -1;46259 -1;46335 -1;45835 -1;45991 -1;46678 -1;46798 -1;46703 -1;46807 -1;47063 -1;47125 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14127 B16320.0;23406 B16320.65;24064 B16320.62;31880 B16320.3;34304 B16320.4;31884 B16320.35;34316 B16320.36;39864 B16320.7;40280 B16320.8;31974 B16320.51;34545 B16320.52;40158 B16320.11;40772 B16320.12;40173 B16320.39;40790 B16320.40;44645 B16320.15;44728 B16320.16;44011 B16320.59;45021 B16320.60;45350 B16320.19;45565 B16320.20;45358 B16320.43;45578 B16320.44;46259 B16320.23;46335 B16320.24;45835 B16320.55;45991 B16320.56;46678 B16320.27;46798 B16320.28;46703 B16320.47;46807 B16320.48;47063 B16320.31;47125 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1056953) 67108864, degreeTerms% "14122 1;14126 -1;26913 -1;29573 -1;31880 -1;34304 -1;33895 -1;36097 -1;39864 -1;40280 -1;38763 -1;39714 -1;40158 -1;40772 -1;44242 -1;44530 -1;44645 -1;44728 -1;39610 -1;41730 -1;45350 -1;45565 -1;42407 -1;43020 -1;46259 -1;46335 -1;46468 -1;46525 -1;46678 -1;46798 -1;46898 -1;46986 -1;47063 -1;47125 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14126 B16320.0;26913 B16320.1;29573 B16320.2;31880 B16320.3;34304 B16320.4;33895 B16320.5;36097 B16320.6;39864 B16320.7;40280 B16320.8;38763 B16320.9;39714 B16320.10;40158 B16320.11;40772 B16320.12;44242 B16320.13;44530 B16320.14;44645 B16320.15;44728 B16320.16;39610 B16320.17;41730 B16320.18;45350 B16320.19;45565 B16320.20;42407 B16320.21;43020 B16320.22;46259 B16320.23;46335 B16320.24;46468 B16320.25;46525 B16320.26;46678 B16320.27;46798 B16320.28;46898 B16320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-347595) 33554432, degreeTerms% "14122 1;14125 -1;26964 -1;29596 -1;31884 -1;34316 -1;33895 -1;36097 -1;39864 -1;40280 -1;38777 -1;39737 -1;40173 -1;40790 -1;44242 -1;44530 -1;44645 -1;44728 -1;39663 -1;41743 -1;45358 -1;45578 -1;42407 -1;43020 -1;46259 -1;46335 -1;46484 -1;46533 -1;46703 -1;46807 -1;46898 -1;46986 -1;47063 -1;47125 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14125 B16320.0;26964 B16320.33;29596 B16320.34;31884 B16320.35;34316 B16320.36;33895 B16320.5;36097 B16320.6;39864 B16320.7;40280 B16320.8;38777 B16320.37;39737 B16320.38;40173 B16320.39;40790 B16320.40;44242 B16320.13;44530 B16320.14;44645 B16320.15;44728 B16320.16;39663 B16320.41;41743 B16320.42;45358 B16320.43;45578 B16320.44;42407 B16320.21;43020 B16320.22;46259 B16320.23;46335 B16320.24;46484 B16320.45;46533 B16320.46;46703 B16320.47;46807 B16320.48;46898 B16320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-951643) 67108864, degreeTerms% "14122 1;14124 -1;30811 -1;31604 -1;31974 -1;34545 -1;38763 -1;39714 -1;40158 -1;40772 -1;38777 -1;39737 -1;40173 -1;40790 -1;44242 -1;44530 -1;44645 -1;44728 -1;44373 -1;45698 -1;45835 -1;45991 -1;46468 -1;46525 -1;46678 -1;46798 -1;46484 -1;46533 -1;46703 -1;46807 -1;46898 -1;46986 -1;47063 -1;47125 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14124 B16320.0;30811 B16320.49;31604 B16320.67;31974 B16320.51;34545 B16320.52;38763 B16320.9;39714 B16320.10;40158 B16320.11;40772 B16320.12;38777 B16320.37;39737 B16320.38;40173 B16320.39;40790 B16320.40;44242 B16320.13;44530 B16320.14;44645 B16320.15;44728 B16320.16;44373 B16320.53;45698 B16320.68;45835 B16320.55;45991 B16320.56;46468 B16320.25;46525 B16320.26;46678 B16320.27;46798 B16320.28;46484 B16320.45;46533 B16320.46;46703 B16320.47;46807 B16320.48;46898 B16320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-130019) 8388608, degreeTerms% "14122 1;14123 -1;37876 -1;38662 -1;44011 -1;45021 -1;39610 -1;41730 -1;45350 -1;45565 -1;39663 -1;41743 -1;45358 -1;45578 -1;42407 -1;43020 -1;46259 -1;46335 -1;44373 -1;45698 -1;45835 -1;45991 -1;46468 -1;46525 -1;46678 -1;46798 -1;46484 -1;46533 -1;46703 -1;46807 -1;46898 -1;46986 -1;47063 -1;47125 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14123 B16320.0;37876 B16320.57;38662 B16320.58;44011 B16320.59;45021 B16320.60;39610 B16320.17;41730 B16320.18;45350 B16320.19;45565 B16320.20;39663 B16320.41;41743 B16320.42;45358 B16320.43;45578 B16320.44;42407 B16320.21;43020 B16320.22;46259 B16320.23;46335 B16320.24;44373 B16320.53;45698 B16320.68;45835 B16320.55;45991 B16320.56;46468 B16320.25;46525 B16320.26;46678 B16320.27;46798 B16320.28;46484 B16320.45;46533 B16320.46;46703 B16320.47;46807 B16320.48;46898 B16320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1894797) 67108864, degreeTerms% "14129 1;14135 -1;23132 -1;24065 -1;29575 -1;34305 -1;29602 -1;34318 -1;36100 -1;40281 -1;31605 -1;34546 -1;39715 -1;40773 -1;39739 -1;40792 -1;44531 -1;44729 -1;38679 -1;45034 -1;41735 -1;45568 -1;41751 -1;45584 -1;43024 -1;46338 -1;45708 -1;45993 -1;46526 -1;46800 -1;46538 -1;46813 -1;46991 -1;47130 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14135 B16320.0;23132 B16320.61;24065 B16320.62;29575 B16320.2;34305 B16320.4;29602 B16320.34;34318 B16320.36;36100 B16320.6;40281 B16320.8;31605 B16320.50;34546 B16320.52;39715 B16320.10;40773 B16320.12;39739 B16320.38;40792 B16320.40;44531 B16320.14;44729 B16320.16;38679 B16320.58;45034 B16320.60;41735 B16320.18;45568 B16320.20;41751 B16320.42;45584 B16320.44;43024 B16320.22;46338 B16320.24;45708 B16320.54;45993 B16320.56;46526 B16320.26;46800 B16320.28;46538 B16320.46;46813 B16320.48;46991 B16320.30;47130 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1708059) 67108864, degreeTerms% "14129 1;14134 -1;23383 -1;24065 -1;31852 -1;34305 -1;31863 -1;34318 -1;39865 -1;40281 -1;31944 -1;34546 -1;40113 -1;40773 -1;40127 -1;40792 -1;44646 -1;44729 -1;43996 -1;45034 -1;45349 -1;45568 -1;45364 -1;45584 -1;46262 -1;46338 -1;45837 -1;45993 -1;46680 -1;46800 -1;46706 -1;46813 -1;47068 -1;47130 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14134 B16320.0;23383 B16320.65;24065 B16320.62;31852 B16320.71;34305 B16320.4;31863 B16320.35;34318 B16320.36;39865 B16320.7;40281 B16320.8;31944 B16320.51;34546 B16320.52;40113 B16320.11;40773 B16320.12;40127 B16320.39;40792 B16320.40;44646 B16320.15;44729 B16320.16;43996 B16320.59;45034 B16320.60;45349 B16320.72;45568 B16320.20;45364 B16320.43;45584 B16320.44;46262 B16320.23;46338 B16320.24;45837 B16320.55;45993 B16320.56;46680 B16320.27;46800 B16320.28;46706 B16320.47;46813 B16320.48;47068 B16320.31;47130 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2042149) 67108864, degreeTerms% "14129 1;14133 -1;26906 -1;29575 -1;31852 -1;34305 -1;33887 -1;36100 -1;39865 -1;40281 -1;38761 -1;39715 -1;40113 -1;40773 -1;44243 -1;44531 -1;44646 -1;44729 -1;39607 -1;41735 -1;45349 -1;45568 -1;42400 -1;43024 -1;46262 -1;46338 -1;46466 -1;46526 -1;46680 -1;46800 -1;46903 -1;46991 -1;47068 -1;47130 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14133 B16320.0;26906 B16320.1;29575 B16320.2;31852 B16320.71;34305 B16320.4;33887 B16320.5;36100 B16320.6;39865 B16320.7;40281 B16320.8;38761 B16320.73;39715 B16320.10;40113 B16320.11;40773 B16320.12;44243 B16320.13;44531 B16320.14;44646 B16320.15;44729 B16320.16;39607 B16320.17;41735 B16320.18;45349 B16320.72;45568 B16320.20;42400 B16320.21;43024 B16320.22;46262 B16320.23;46338 B16320.24;46466 B16320.74;46526 B16320.26;46680 B16320.27;46800 B16320.28;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-264225) 8388608, degreeTerms% "14129 1;14132 -1;26965 -1;29602 -1;31863 -1;34318 -1;33887 -1;36100 -1;39865 -1;40281 -1;38778 -1;39739 -1;40127 -1;40792 -1;44243 -1;44531 -1;44646 -1;44729 -1;39684 -1;41751 -1;45364 -1;45584 -1;42400 -1;43024 -1;46262 -1;46338 -1;46485 -1;46538 -1;46706 -1;46813 -1;46903 -1;46991 -1;47068 -1;47130 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14132 B16320.0;26965 B16320.33;29602 B16320.34;31863 B16320.35;34318 B16320.36;33887 B16320.5;36100 B16320.6;39865 B16320.7;40281 B16320.8;38778 B16320.37;39739 B16320.38;40127 B16320.39;40792 B16320.40;44243 B16320.13;44531 B16320.14;44646 B16320.15;44729 B16320.16;39684 B16320.41;41751 B16320.42;45364 B16320.43;45584 B16320.44;42400 B16320.21;43024 B16320.22;46262 B16320.23;46338 B16320.24;46485 B16320.45;46538 B16320.46;46706 B16320.47;46813 B16320.48;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1661353) 67108864, degreeTerms% "14129 1;14131 -1;30812 -1;31605 -1;31944 -1;34546 -1;38761 -1;39715 -1;40113 -1;40773 -1;38778 -1;39739 -1;40127 -1;40792 -1;44243 -1;44531 -1;44646 -1;44729 -1;44393 -1;45708 -1;45837 -1;45993 -1;46466 -1;46526 -1;46680 -1;46800 -1;46485 -1;46538 -1;46706 -1;46813 -1;46903 -1;46991 -1;47068 -1;47130 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14131 B16320.0;30812 B16320.49;31605 B16320.50;31944 B16320.51;34546 B16320.52;38761 B16320.73;39715 B16320.10;40113 B16320.11;40773 B16320.12;38778 B16320.37;39739 B16320.38;40127 B16320.39;40792 B16320.40;44243 B16320.13;44531 B16320.14;44646 B16320.15;44729 B16320.16;44393 B16320.53;45708 B16320.54;45837 B16320.55;45993 B16320.56;46466 B16320.74;46526 B16320.26;46680 B16320.27;46800 B16320.28;46485 B16320.45;46538 B16320.46;46706 B16320.47;46813 B16320.48;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1100097) 33554432, degreeTerms% "14129 1;14130 -1;37902 -1;38679 -1;43996 -1;45034 -1;39607 -1;41735 -1;45349 -1;45568 -1;39684 -1;41751 -1;45364 -1;45584 -1;42400 -1;43024 -1;46262 -1;46338 -1;44393 -1;45708 -1;45837 -1;45993 -1;46466 -1;46526 -1;46680 -1;46800 -1;46485 -1;46538 -1;46706 -1;46813 -1;46903 -1;46991 -1;47068 -1;47130 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14130 B16320.0;37902 B16320.57;38679 B16320.58;43996 B16320.59;45034 B16320.60;39607 B16320.17;41735 B16320.18;45349 B16320.72;45568 B16320.20;39684 B16320.41;41751 B16320.42;45364 B16320.43;45584 B16320.44;42400 B16320.21;43024 B16320.22;46262 B16320.23;46338 B16320.24;44393 B16320.53;45708 B16320.54;45837 B16320.55;45993 B16320.56;46466 B16320.74;46526 B16320.26;46680 B16320.27;46800 B16320.28;46485 B16320.45;46538 B16320.46;46706 B16320.47;46813 B16320.48;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-214303) 16777216, degreeTerms% "14136 1;14142 -1;23133 -1;24066 -1;29579 -1;34306 -1;29598 -1;34317 -1;36102 -1;40282 -1;31606 -1;34547 -1;39716 -1;40774 -1;39738 -1;40791 -1;44532 -1;44730 -1;38681 -1;45035 -1;41738 -1;45571 -1;41748 -1;45581 -1;43026 -1;46340 -1;45709 -1;45994 -1;46527 -1;46801 -1;46537 -1;46812 -1;46992 -1;47131 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14142 B16320.0;23133 B16320.61;24066 B16320.62;29579 B16320.2;34306 B16320.4;29598 B16320.34;34317 B16320.36;36102 B16320.6;40282 B16320.8;31606 B16320.50;34547 B16320.52;39716 B16320.10;40774 B16320.12;39738 B16320.38;40791 B16320.40;44532 B16320.14;44730 B16320.16;38681 B16320.58;45035 B16320.60;41738 B16320.18;45571 B16320.20;41748 B16320.42;45581 B16320.44;43026 B16320.22;46340 B16320.24;45709 B16320.54;45994 B16320.56;46527 B16320.26;46801 B16320.28;46537 B16320.46;46812 B16320.48;46992 B16320.30;47131 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-696599) 67108864, degreeTerms% "14136 1;14141 -1;23384 -1;24066 -1;31862 -1;34306 -1;31856 -1;34317 -1;39866 -1;40282 -1;31945 -1;34547 -1;40125 -1;40774 -1;40115 -1;40791 -1;44647 -1;44730 -1;43997 -1;45035 -1;45352 -1;45571 -1;45361 -1;45581 -1;46265 -1;46340 -1;45838 -1;45994 -1;46681 -1;46801 -1;46705 -1;46812 -1;47069 -1;47131 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14141 B16320.0;23384 B16320.75;24066 B16320.62;31862 B16320.3;34306 B16320.4;31856 B16320.76;34317 B16320.36;39866 B16320.7;40282 B16320.8;31945 B16320.77;34547 B16320.52;40125 B16320.11;40774 B16320.12;40115 B16320.39;40791 B16320.40;44647 B16320.15;44730 B16320.16;43997 B16320.78;45035 B16320.60;45352 B16320.19;45571 B16320.20;45361 B16320.43;45581 B16320.44;46265 B16320.23;46340 B16320.24;45838 B16320.55;45994 B16320.56;46681 B16320.27;46801 B16320.28;46705 B16320.47;46812 B16320.48;47069 B16320.31;47131 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-390897) 33554432, degreeTerms% "14136 1;14140 -1;26914 -1;29579 -1;31862 -1;34306 -1;33891 -1;36102 -1;39866 -1;40282 -1;38764 -1;39716 -1;40125 -1;40774 -1;44244 -1;44532 -1;44647 -1;44730 -1;39616 -1;41738 -1;45352 -1;45571 -1;42404 -1;43026 -1;46265 -1;46340 -1;46469 -1;46527 -1;46681 -1;46801 -1;46904 -1;46992 -1;47069 -1;47131 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14140 B16320.0;26914 B16320.1;29579 B16320.2;31862 B16320.3;34306 B16320.4;33891 B16320.5;36102 B16320.6;39866 B16320.7;40282 B16320.8;38764 B16320.9;39716 B16320.10;40125 B16320.11;40774 B16320.12;44244 B16320.13;44532 B16320.14;44647 B16320.15;44730 B16320.16;39616 B16320.17;41738 B16320.18;45352 B16320.19;45571 B16320.20;42404 B16320.21;43026 B16320.22;46265 B16320.23;46340 B16320.24;46469 B16320.25;46527 B16320.26;46681 B16320.27;46801 B16320.28;46904 B16320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-84479) 8388608, degreeTerms% "14136 1;14139 -1;26922 -1;29598 -1;31856 -1;34317 -1;33891 -1;36102 -1;39866 -1;40282 -1;38772 -1;39738 -1;40115 -1;40791 -1;44244 -1;44532 -1;44647 -1;44730 -1;39636 -1;41748 -1;45361 -1;45581 -1;42404 -1;43026 -1;46265 -1;46340 -1;46481 -1;46537 -1;46705 -1;46812 -1;46904 -1;46992 -1;47069 -1;47131 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14139 B16320.0;26922 B16320.33;29598 B16320.34;31856 B16320.76;34317 B16320.36;33891 B16320.5;36102 B16320.6;39866 B16320.7;40282 B16320.8;38772 B16320.79;39738 B16320.38;40115 B16320.39;40791 B16320.40;44244 B16320.13;44532 B16320.14;44647 B16320.15;44730 B16320.16;39636 B16320.41;41748 B16320.42;45361 B16320.43;45581 B16320.44;42404 B16320.21;43026 B16320.22;46265 B16320.23;46340 B16320.24;46481 B16320.80;46537 B16320.46;46705 B16320.47;46812 B16320.48;46904 B16320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1932791) 67108864, degreeTerms% "14136 1;14138 -1;30813 -1;31606 -1;31945 -1;34547 -1;38764 -1;39716 -1;40125 -1;40774 -1;38772 -1;39738 -1;40115 -1;40791 -1;44244 -1;44532 -1;44647 -1;44730 -1;44394 -1;45709 -1;45838 -1;45994 -1;46469 -1;46527 -1;46681 -1;46801 -1;46481 -1;46537 -1;46705 -1;46812 -1;46904 -1;46992 -1;47069 -1;47131 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14138 B16320.0;30813 B16320.49;31606 B16320.50;31945 B16320.77;34547 B16320.52;38764 B16320.9;39716 B16320.10;40125 B16320.11;40774 B16320.12;38772 B16320.79;39738 B16320.38;40115 B16320.39;40791 B16320.40;44244 B16320.13;44532 B16320.14;44647 B16320.15;44730 B16320.16;44394 B16320.53;45709 B16320.54;45838 B16320.55;45994 B16320.56;46469 B16320.25;46527 B16320.26;46681 B16320.27;46801 B16320.28;46481 B16320.80;46537 B16320.46;46705 B16320.47;46812 B16320.48;46904 B16320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1101357) 33554432, degreeTerms% "14136 1;14137 -1;37904 -1;38681 -1;43997 -1;45035 -1;39616 -1;41738 -1;45352 -1;45571 -1;39636 -1;41748 -1;45361 -1;45581 -1;42404 -1;43026 -1;46265 -1;46340 -1;44394 -1;45709 -1;45838 -1;45994 -1;46469 -1;46527 -1;46681 -1;46801 -1;46481 -1;46537 -1;46705 -1;46812 -1;46904 -1;46992 -1;47069 -1;47131 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14137 B16320.0;37904 B16320.57;38681 B16320.58;43997 B16320.78;45035 B16320.60;39616 B16320.17;41738 B16320.18;45352 B16320.19;45571 B16320.20;39636 B16320.41;41748 B16320.42;45361 B16320.43;45581 B16320.44;42404 B16320.21;43026 B16320.22;46265 B16320.23;46340 B16320.24;44394 B16320.53;45709 B16320.54;45838 B16320.55;45994 B16320.56;46469 B16320.25;46527 B16320.26;46681 B16320.27;46801 B16320.28;46481 B16320.80;46537 B16320.46;46705 B16320.47;46812 B16320.48;46904 B16320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-658779) 33554432, degreeTerms% "14143 1;14149 -1;23134 -1;24067 -1;29580 -1;34308 -1;29603 -1;34320 -1;36104 -1;40284 -1;31607 -1;34549 -1;39717 -1;40775 -1;39740 -1;40794 -1;44533 -1;44731 -1;38676 -1;45033 -1;41740 -1;45574 -1;41753 -1;45587 -1;43028 -1;46343 -1;45710 -1;45995 -1;46528 -1;46802 -1;46539 -1;46814 -1;46993 -1;47132 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14149 B16320.0;23134 B16320.61;24067 B16320.62;29580 B16320.2;34308 B16320.4;29603 B16320.34;34320 B16320.36;36104 B16320.6;40284 B16320.8;31607 B16320.50;34549 B16320.52;39717 B16320.10;40775 B16320.12;39740 B16320.38;40794 B16320.40;44533 B16320.14;44731 B16320.16;38676 B16320.58;45033 B16320.60;41740 B16320.18;45574 B16320.20;41753 B16320.42;45587 B16320.44;43028 B16320.22;46343 B16320.24;45710 B16320.54;45995 B16320.56;46528 B16320.26;46802 B16320.28;46539 B16320.46;46814 B16320.48;46993 B16320.30;47132 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-817507) 67108864, degreeTerms% "14143 1;14148 -1;23392 -1;24067 -1;31869 -1;34308 -1;31873 -1;34320 -1;39868 -1;40284 -1;31961 -1;34549 -1;40146 -1;40775 -1;40148 -1;40794 -1;44649 -1;44731 -1;43978 -1;45033 -1;45354 -1;45574 -1;45367 -1;45587 -1;46269 -1;46343 -1;45839 -1;45995 -1;46682 -1;46802 -1;46707 -1;46814 -1;47070 -1;47132 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14148 B16320.0;23392 B16320.65;24067 B16320.62;31869 B16320.71;34308 B16320.4;31873 B16320.76;34320 B16320.36;39868 B16320.7;40284 B16320.8;31961 B16320.51;34549 B16320.52;40146 B16320.11;40775 B16320.12;40148 B16320.39;40794 B16320.40;44649 B16320.15;44731 B16320.16;43978 B16320.59;45033 B16320.60;45354 B16320.72;45574 B16320.20;45367 B16320.43;45587 B16320.44;46269 B16320.23;46343 B16320.24;45839 B16320.55;45995 B16320.56;46682 B16320.27;46802 B16320.28;46707 B16320.47;46814 B16320.48;47070 B16320.31;47132 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-532875) 33554432, degreeTerms% "14143 1;14147 -1;26915 -1;29580 -1;31869 -1;34308 -1;33897 -1;36104 -1;39868 -1;40284 -1;38765 -1;39717 -1;40146 -1;40775 -1;44245 -1;44533 -1;44649 -1;44731 -1;39611 -1;41740 -1;45354 -1;45574 -1;42410 -1;43028 -1;46269 -1;46343 -1;46470 -1;46528 -1;46682 -1;46802 -1;46905 -1;46993 -1;47070 -1;47132 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14147 B16320.0;26915 B16320.1;29580 B16320.2;31869 B16320.71;34308 B16320.4;33897 B16320.5;36104 B16320.6;39868 B16320.7;40284 B16320.8;38765 B16320.9;39717 B16320.10;40146 B16320.11;40775 B16320.12;44245 B16320.13;44533 B16320.14;44649 B16320.15;44731 B16320.16;39611 B16320.17;41740 B16320.18;45354 B16320.72;45574 B16320.20;42410 B16320.21;43028 B16320.22;46269 B16320.23;46343 B16320.24;46470 B16320.25;46528 B16320.26;46682 B16320.27;46802 B16320.28;46905 B16320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-796101) 67108864, degreeTerms% "14143 1;14146 -1;26966 -1;29603 -1;31873 -1;34320 -1;33897 -1;36104 -1;39868 -1;40284 -1;38779 -1;39740 -1;40148 -1;40794 -1;44245 -1;44533 -1;44649 -1;44731 -1;39670 -1;41753 -1;45367 -1;45587 -1;42410 -1;43028 -1;46269 -1;46343 -1;46486 -1;46539 -1;46707 -1;46814 -1;46905 -1;46993 -1;47070 -1;47132 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14146 B16320.0;26966 B16320.33;29603 B16320.34;31873 B16320.76;34320 B16320.36;33897 B16320.5;36104 B16320.6;39868 B16320.7;40284 B16320.8;38779 B16320.37;39740 B16320.38;40148 B16320.39;40794 B16320.40;44245 B16320.13;44533 B16320.14;44649 B16320.15;44731 B16320.16;39670 B16320.41;41753 B16320.42;45367 B16320.43;45587 B16320.44;42410 B16320.21;43028 B16320.22;46269 B16320.23;46343 B16320.24;46486 B16320.45;46539 B16320.46;46707 B16320.47;46814 B16320.48;46905 B16320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-958669) 67108864, degreeTerms% "14143 1;14145 -1;30814 -1;31607 -1;31961 -1;34549 -1;38765 -1;39717 -1;40146 -1;40775 -1;38779 -1;39740 -1;40148 -1;40794 -1;44245 -1;44533 -1;44649 -1;44731 -1;44379 -1;45710 -1;45839 -1;45995 -1;46470 -1;46528 -1;46682 -1;46802 -1;46486 -1;46539 -1;46707 -1;46814 -1;46905 -1;46993 -1;47070 -1;47132 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14145 B16320.0;30814 B16320.49;31607 B16320.50;31961 B16320.51;34549 B16320.52;38765 B16320.9;39717 B16320.10;40146 B16320.11;40775 B16320.12;38779 B16320.37;39740 B16320.38;40148 B16320.39;40794 B16320.40;44245 B16320.13;44533 B16320.14;44649 B16320.15;44731 B16320.16;44379 B16320.53;45710 B16320.54;45839 B16320.55;45995 B16320.56;46470 B16320.25;46528 B16320.26;46682 B16320.27;46802 B16320.28;46486 B16320.45;46539 B16320.46;46707 B16320.47;46814 B16320.48;46905 B16320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-179363) 16777216, degreeTerms% "14143 1;14144 -1;37884 -1;38676 -1;43978 -1;45033 -1;39611 -1;41740 -1;45354 -1;45574 -1;39670 -1;41753 -1;45367 -1;45587 -1;42410 -1;43028 -1;46269 -1;46343 -1;44379 -1;45710 -1;45839 -1;45995 -1;46470 -1;46528 -1;46682 -1;46802 -1;46486 -1;46539 -1;46707 -1;46814 -1;46905 -1;46993 -1;47070 -1;47132 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14144 B16320.0;37884 B16320.57;38676 B16320.58;43978 B16320.59;45033 B16320.60;39611 B16320.17;41740 B16320.18;45354 B16320.72;45574 B16320.20;39670 B16320.41;41753 B16320.42;45367 B16320.43;45587 B16320.44;42410 B16320.21;43028 B16320.22;46269 B16320.23;46343 B16320.24;44379 B16320.53;45710 B16320.54;45839 B16320.55;45995 B16320.56;46470 B16320.25;46528 B16320.26;46682 B16320.27;46802 B16320.28;46486 B16320.45;46539 B16320.46;46707 B16320.47;46814 B16320.48;46905 B16320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-317603) 16777216, degreeTerms% "14150 1;14156 -1;23135 -1;24068 -1;29576 -1;34309 -1;29599 -1;34321 -1;36099 -1;40285 -1;31608 -1;34553 -1;39719 -1;40777 -1;39742 -1;40796 -1;44534 -1;44732 -1;38678 -1;45037 -1;41734 -1;45567 -1;41747 -1;45580 -1;43023 -1;46337 -1;45712 -1;46000 -1;46529 -1;46803 -1;46540 -1;46815 -1;46994 -1;47133 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14156 B16320.0;23135 B16320.61;24068 B16320.62;29576 B16320.2;34309 B16320.4;29599 B16320.34;34321 B16320.36;36099 B16320.6;40285 B16320.8;31608 B16320.50;34553 B16320.52;39719 B16320.10;40777 B16320.12;39742 B16320.38;40796 B16320.40;44534 B16320.14;44732 B16320.16;38678 B16320.58;45037 B16320.60;41734 B16320.18;45567 B16320.20;41747 B16320.42;45580 B16320.44;43023 B16320.22;46337 B16320.24;45712 B16320.54;46000 B16320.56;46529 B16320.63;46803 B16320.64;46540 B16320.46;46815 B16320.48;46994 B16320.30;47133 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1067331) 67108864, degreeTerms% "14150 1;14155 -1;23407 -1;24068 -1;31878 -1;34309 -1;31885 -1;34321 -1;39869 -1;40285 -1;31978 -1;34553 -1;40160 -1;40777 -1;40175 -1;40796 -1;44650 -1;44732 -1;44023 -1;45037 -1;45348 -1;45567 -1;45360 -1;45580 -1;46261 -1;46337 -1;45844 -1;46000 -1;46687 -1;46803 -1;46712 -1;46815 -1;47071 -1;47133 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14155 B16320.0;23407 B16320.65;24068 B16320.62;31878 B16320.71;34309 B16320.4;31885 B16320.35;34321 B16320.36;39869 B16320.7;40285 B16320.8;31978 B16320.51;34553 B16320.52;40160 B16320.11;40777 B16320.12;40175 B16320.39;40796 B16320.40;44650 B16320.15;44732 B16320.16;44023 B16320.59;45037 B16320.60;45348 B16320.72;45567 B16320.20;45360 B16320.43;45580 B16320.44;46261 B16320.23;46337 B16320.24;45844 B16320.55;46000 B16320.56;46687 B16320.27;46803 B16320.64;46712 B16320.47;46815 B16320.48;47071 B16320.31;47133 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-122305) 8388608, degreeTerms% "14150 1;14154 -1;26907 -1;29576 -1;31878 -1;34309 -1;33878 -1;36099 -1;39869 -1;40285 -1;38762 -1;39719 -1;40160 -1;40777 -1;44246 -1;44534 -1;44650 -1;44732 -1;39606 -1;41734 -1;45348 -1;45567 -1;42390 -1;43023 -1;46261 -1;46337 -1;46467 -1;46529 -1;46687 -1;46803 -1;46906 -1;46994 -1;47071 -1;47133 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14154 B16320.0;26907 B16320.1;29576 B16320.2;31878 B16320.71;34309 B16320.4;33878 B16320.5;36099 B16320.6;39869 B16320.7;40285 B16320.8;38762 B16320.73;39719 B16320.10;40160 B16320.11;40777 B16320.12;44246 B16320.13;44534 B16320.14;44650 B16320.15;44732 B16320.16;39606 B16320.17;41734 B16320.18;45348 B16320.72;45567 B16320.20;42390 B16320.21;43023 B16320.22;46261 B16320.23;46337 B16320.24;46467 B16320.74;46529 B16320.63;46687 B16320.27;46803 B16320.64;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1143181) 67108864, degreeTerms% "14150 1;14153 -1;26932 -1;29599 -1;31885 -1;34321 -1;33878 -1;36099 -1;39869 -1;40285 -1;38780 -1;39742 -1;40175 -1;40796 -1;44246 -1;44534 -1;44650 -1;44732 -1;39625 -1;41747 -1;45360 -1;45580 -1;42390 -1;43023 -1;46261 -1;46337 -1;46490 -1;46540 -1;46712 -1;46815 -1;46906 -1;46994 -1;47071 -1;47133 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14153 B16320.0;26932 B16320.33;29599 B16320.34;31885 B16320.35;34321 B16320.36;33878 B16320.5;36099 B16320.6;39869 B16320.7;40285 B16320.8;38780 B16320.37;39742 B16320.38;40175 B16320.39;40796 B16320.40;44246 B16320.13;44534 B16320.14;44650 B16320.15;44732 B16320.16;39625 B16320.41;41747 B16320.42;45360 B16320.43;45580 B16320.44;42390 B16320.21;43023 B16320.22;46261 B16320.23;46337 B16320.24;46490 B16320.45;46540 B16320.46;46712 B16320.47;46815 B16320.48;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1085473) 67108864, degreeTerms% "14150 1;14152 -1;30815 -1;31608 -1;31978 -1;34553 -1;38762 -1;39719 -1;40160 -1;40777 -1;38780 -1;39742 -1;40175 -1;40796 -1;44246 -1;44534 -1;44650 -1;44732 -1;44395 -1;45712 -1;45844 -1;46000 -1;46467 -1;46529 -1;46687 -1;46803 -1;46490 -1;46540 -1;46712 -1;46815 -1;46906 -1;46994 -1;47071 -1;47133 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14152 B16320.0;30815 B16320.49;31608 B16320.50;31978 B16320.51;34553 B16320.52;38762 B16320.73;39719 B16320.10;40160 B16320.11;40777 B16320.12;38780 B16320.37;39742 B16320.38;40175 B16320.39;40796 B16320.40;44246 B16320.13;44534 B16320.14;44650 B16320.15;44732 B16320.16;44395 B16320.53;45712 B16320.54;45844 B16320.55;46000 B16320.56;46467 B16320.74;46529 B16320.63;46687 B16320.27;46803 B16320.64;46490 B16320.45;46540 B16320.46;46712 B16320.47;46815 B16320.48;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1201373) 67108864, degreeTerms% "14150 1;14151 -1;37901 -1;38678 -1;44023 -1;45037 -1;39606 -1;41734 -1;45348 -1;45567 -1;39625 -1;41747 -1;45360 -1;45580 -1;42390 -1;43023 -1;46261 -1;46337 -1;44395 -1;45712 -1;45844 -1;46000 -1;46467 -1;46529 -1;46687 -1;46803 -1;46490 -1;46540 -1;46712 -1;46815 -1;46906 -1;46994 -1;47071 -1;47133 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14151 B16320.0;37901 B16320.57;38678 B16320.58;44023 B16320.59;45037 B16320.60;39606 B16320.17;41734 B16320.18;45348 B16320.72;45567 B16320.20;39625 B16320.41;41747 B16320.42;45360 B16320.43;45580 B16320.44;42390 B16320.21;43023 B16320.22;46261 B16320.23;46337 B16320.24;44395 B16320.53;45712 B16320.54;45844 B16320.55;46000 B16320.56;46467 B16320.74;46529 B16320.63;46687 B16320.27;46803 B16320.64;46490 B16320.45;46540 B16320.46;46712 B16320.47;46815 B16320.48;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-913669) 67108864, degreeTerms% "14157 1;14163 -1;23136 -1;24069 -1;29577 -1;34310 -1;29604 -1;34324 -1;36101 -1;40287 -1;31605 -1;34550 -1;39718 -1;40776 -1;39744 -1;40798 -1;44535 -1;44733 -1;38680 -1;45038 -1;41737 -1;45570 -1;41752 -1;45585 -1;43025 -1;46339 -1;45708 -1;45998 -1;46529 -1;46803 -1;46542 -1;46817 -1;46995 -1;47134 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14163 B16320.0;23136 B16320.61;24069 B16320.62;29577 B16320.2;34310 B16320.4;29604 B16320.34;34324 B16320.36;36101 B16320.6;40287 B16320.8;31605 B16320.67;34550 B16320.52;39718 B16320.10;40776 B16320.12;39744 B16320.38;40798 B16320.40;44535 B16320.14;44733 B16320.16;38680 B16320.58;45038 B16320.60;41737 B16320.18;45570 B16320.20;41752 B16320.42;45585 B16320.44;43025 B16320.22;46339 B16320.24;45708 B16320.68;45998 B16320.56;46529 B16320.26;46803 B16320.28;46542 B16320.46;46817 B16320.48;46995 B16320.30;47134 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-267427) 33554432, degreeTerms% "14157 1;14162 -1;23408 -1;24069 -1;31879 -1;34310 -1;31888 -1;34324 -1;39871 -1;40287 -1;31975 -1;34550 -1;40159 -1;40776 -1;40177 -1;40798 -1;44652 -1;44733 -1;44024 -1;45038 -1;45351 -1;45570 -1;45365 -1;45585 -1;46264 -1;46339 -1;45842 -1;45998 -1;46686 -1;46803 -1;46713 -1;46817 -1;47072 -1;47134 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14162 B16320.0;23408 B16320.65;24069 B16320.62;31879 B16320.71;34310 B16320.4;31888 B16320.35;34324 B16320.36;39871 B16320.7;40287 B16320.8;31975 B16320.51;34550 B16320.52;40159 B16320.11;40776 B16320.12;40177 B16320.39;40798 B16320.40;44652 B16320.15;44733 B16320.16;44024 B16320.59;45038 B16320.60;45351 B16320.72;45570 B16320.20;45365 B16320.43;45585 B16320.44;46264 B16320.23;46339 B16320.24;45842 B16320.55;45998 B16320.56;46686 B16320.27;46803 B16320.28;46713 B16320.47;46817 B16320.48;47072 B16320.31;47134 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-471983) 33554432, degreeTerms% "14157 1;14161 -1;26908 -1;29577 -1;31879 -1;34310 -1;33888 -1;36101 -1;39871 -1;40287 -1;38748 -1;39718 -1;40159 -1;40776 -1;44247 -1;44535 -1;44652 -1;44733 -1;39608 -1;41737 -1;45351 -1;45570 -1;42402 -1;43025 -1;46264 -1;46339 -1;46452 -1;46529 -1;46686 -1;46803 -1;46907 -1;46995 -1;47072 -1;47134 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14161 B16320.0;26908 B16320.1;29577 B16320.2;31879 B16320.71;34310 B16320.4;33888 B16320.5;36101 B16320.6;39871 B16320.7;40287 B16320.8;38748 B16320.73;39718 B16320.10;40159 B16320.11;40776 B16320.12;44247 B16320.13;44535 B16320.14;44652 B16320.15;44733 B16320.16;39608 B16320.17;41737 B16320.18;45351 B16320.72;45570 B16320.20;42402 B16320.21;43025 B16320.22;46264 B16320.23;46339 B16320.24;46452 B16320.74;46529 B16320.26;46686 B16320.27;46803 B16320.28;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-916373) 67108864, degreeTerms% "14157 1;14160 -1;26967 -1;29604 -1;31888 -1;34324 -1;33888 -1;36101 -1;39871 -1;40287 -1;38782 -1;39744 -1;40177 -1;40798 -1;44247 -1;44535 -1;44652 -1;44733 -1;39685 -1;41752 -1;45365 -1;45585 -1;42402 -1;43025 -1;46264 -1;46339 -1;46491 -1;46542 -1;46713 -1;46817 -1;46907 -1;46995 -1;47072 -1;47134 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14160 B16320.0;26967 B16320.33;29604 B16320.34;31888 B16320.35;34324 B16320.36;33888 B16320.5;36101 B16320.6;39871 B16320.7;40287 B16320.8;38782 B16320.37;39744 B16320.38;40177 B16320.39;40798 B16320.40;44247 B16320.13;44535 B16320.14;44652 B16320.15;44733 B16320.16;39685 B16320.41;41752 B16320.42;45365 B16320.43;45585 B16320.44;42402 B16320.21;43025 B16320.22;46264 B16320.23;46339 B16320.24;46491 B16320.45;46542 B16320.46;46713 B16320.47;46817 B16320.48;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-627023) 67108864, degreeTerms% "14157 1;14159 -1;30789 -1;31605 -1;31975 -1;34550 -1;38748 -1;39718 -1;40159 -1;40776 -1;38782 -1;39744 -1;40177 -1;40798 -1;44247 -1;44535 -1;44652 -1;44733 -1;44356 -1;45708 -1;45842 -1;45998 -1;46452 -1;46529 -1;46686 -1;46803 -1;46491 -1;46542 -1;46713 -1;46817 -1;46907 -1;46995 -1;47072 -1;47134 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14159 B16320.0;30789 B16320.49;31605 B16320.67;31975 B16320.51;34550 B16320.52;38748 B16320.73;39718 B16320.10;40159 B16320.11;40776 B16320.12;38782 B16320.37;39744 B16320.38;40177 B16320.39;40798 B16320.40;44247 B16320.13;44535 B16320.14;44652 B16320.15;44733 B16320.16;44356 B16320.53;45708 B16320.68;45842 B16320.55;45998 B16320.56;46452 B16320.74;46529 B16320.26;46686 B16320.27;46803 B16320.28;46491 B16320.45;46542 B16320.46;46713 B16320.47;46817 B16320.48;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-992399) 67108864, degreeTerms% "14157 1;14158 -1;37903 -1;38680 -1;44024 -1;45038 -1;39608 -1;41737 -1;45351 -1;45570 -1;39685 -1;41752 -1;45365 -1;45585 -1;42402 -1;43025 -1;46264 -1;46339 -1;44356 -1;45708 -1;45842 -1;45998 -1;46452 -1;46529 -1;46686 -1;46803 -1;46491 -1;46542 -1;46713 -1;46817 -1;46907 -1;46995 -1;47072 -1;47134 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14158 B16320.0;37903 B16320.57;38680 B16320.58;44024 B16320.59;45038 B16320.60;39608 B16320.17;41737 B16320.18;45351 B16320.72;45570 B16320.20;39685 B16320.41;41752 B16320.42;45365 B16320.43;45585 B16320.44;42402 B16320.21;43025 B16320.22;46264 B16320.23;46339 B16320.24;44356 B16320.53;45708 B16320.68;45842 B16320.55;45998 B16320.56;46452 B16320.74;46529 B16320.26;46686 B16320.27;46803 B16320.28;46491 B16320.45;46542 B16320.46;46713 B16320.47;46817 B16320.48;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-611389) 67108864, degreeTerms% "14164 1;14170 -1;23137 -1;24070 -1;29581 -1;34312 -1;29600 -1;34322 -1;36103 -1;40289 -1;31606 -1;34551 -1;39721 -1;40778 -1;39741 -1;40795 -1;44536 -1;44735 -1;38682 -1;45039 -1;41739 -1;45572 -1;41750 -1;45583 -1;43027 -1;46341 -1;45709 -1;45999 -1;46530 -1;46804 -1;46541 -1;46816 -1;46996 -1;47135 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14170 B16320.0;23137 B16320.61;24070 B16320.62;29581 B16320.2;34312 B16320.4;29600 B16320.34;34322 B16320.36;36103 B16320.6;40289 B16320.8;31606 B16320.67;34551 B16320.52;39721 B16320.10;40778 B16320.12;39741 B16320.38;40795 B16320.40;44536 B16320.14;44735 B16320.16;38682 B16320.58;45039 B16320.60;41739 B16320.18;45572 B16320.20;41750 B16320.42;45583 B16320.44;43027 B16320.22;46341 B16320.24;45709 B16320.68;45999 B16320.56;46530 B16320.26;46804 B16320.28;46541 B16320.46;46816 B16320.48;46996 B16320.30;47135 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-293031) 16777216, degreeTerms% "14164 1;14169 -1;23409 -1;24070 -1;31881 -1;34312 -1;31886 -1;34322 -1;39873 -1;40289 -1;31976 -1;34551 -1;40162 -1;40778 -1;40174 -1;40795 -1;44654 -1;44735 -1;44025 -1;45039 -1;45353 -1;45572 -1;45363 -1;45583 -1;46267 -1;46341 -1;45843 -1;45999 -1;46688 -1;46804 -1;46711 -1;46816 -1;47073 -1;47135 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14169 B16320.0;23409 B16320.65;24070 B16320.62;31881 B16320.3;34312 B16320.4;31886 B16320.35;34322 B16320.36;39873 B16320.7;40289 B16320.8;31976 B16320.51;34551 B16320.52;40162 B16320.11;40778 B16320.12;40174 B16320.39;40795 B16320.40;44654 B16320.15;44735 B16320.16;44025 B16320.59;45039 B16320.60;45353 B16320.19;45572 B16320.20;45363 B16320.43;45583 B16320.44;46267 B16320.23;46341 B16320.24;45843 B16320.55;45999 B16320.56;46688 B16320.27;46804 B16320.28;46711 B16320.47;46816 B16320.48;47073 B16320.31;47135 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-89437) 8388608, degreeTerms% "14164 1;14168 -1;26916 -1;29581 -1;31881 -1;34312 -1;33892 -1;36103 -1;39873 -1;40289 -1;38764 -1;39721 -1;40162 -1;40778 -1;44249 -1;44536 -1;44654 -1;44735 -1;39617 -1;41739 -1;45353 -1;45572 -1;42406 -1;43027 -1;46267 -1;46341 -1;46469 -1;46530 -1;46688 -1;46804 -1;46908 -1;46996 -1;47073 -1;47135 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14168 B16320.0;26916 B16320.1;29581 B16320.2;31881 B16320.3;34312 B16320.4;33892 B16320.5;36103 B16320.6;39873 B16320.7;40289 B16320.8;38764 B16320.73;39721 B16320.10;40162 B16320.11;40778 B16320.12;44249 B16320.13;44536 B16320.14;44654 B16320.15;44735 B16320.16;39617 B16320.17;41739 B16320.18;45353 B16320.19;45572 B16320.20;42406 B16320.21;43027 B16320.22;46267 B16320.23;46341 B16320.24;46469 B16320.74;46530 B16320.26;46688 B16320.27;46804 B16320.28;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3431) 262144, degreeTerms% "14164 1;14167 -1;26941 -1;29600 -1;31886 -1;34322 -1;33892 -1;36103 -1;39873 -1;40289 -1;38756 -1;39741 -1;40174 -1;40795 -1;44249 -1;44536 -1;44654 -1;44735 -1;39646 -1;41750 -1;45363 -1;45583 -1;42406 -1;43027 -1;46267 -1;46341 -1;46463 -1;46541 -1;46711 -1;46816 -1;46908 -1;46996 -1;47073 -1;47135 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14167 B16320.0;26941 B16320.33;29600 B16320.34;31886 B16320.35;34322 B16320.36;33892 B16320.5;36103 B16320.6;39873 B16320.7;40289 B16320.8;38756 B16320.79;39741 B16320.38;40174 B16320.39;40795 B16320.40;44249 B16320.13;44536 B16320.14;44654 B16320.15;44735 B16320.16;39646 B16320.41;41750 B16320.42;45363 B16320.43;45583 B16320.44;42406 B16320.21;43027 B16320.22;46267 B16320.23;46341 B16320.24;46463 B16320.80;46541 B16320.46;46711 B16320.47;46816 B16320.48;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-143091) 16777216, degreeTerms% "14164 1;14166 -1;30790 -1;31606 -1;31976 -1;34551 -1;38764 -1;39721 -1;40162 -1;40778 -1;38756 -1;39741 -1;40174 -1;40795 -1;44249 -1;44536 -1;44654 -1;44735 -1;44357 -1;45709 -1;45843 -1;45999 -1;46469 -1;46530 -1;46688 -1;46804 -1;46463 -1;46541 -1;46711 -1;46816 -1;46908 -1;46996 -1;47073 -1;47135 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14166 B16320.0;30790 B16320.81;31606 B16320.67;31976 B16320.51;34551 B16320.52;38764 B16320.73;39721 B16320.10;40162 B16320.11;40778 B16320.12;38756 B16320.79;39741 B16320.38;40174 B16320.39;40795 B16320.40;44249 B16320.13;44536 B16320.14;44654 B16320.15;44735 B16320.16;44357 B16320.82;45709 B16320.68;45843 B16320.55;45999 B16320.56;46469 B16320.74;46530 B16320.26;46688 B16320.27;46804 B16320.28;46463 B16320.80;46541 B16320.46;46711 B16320.47;46816 B16320.48;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-133075) 67108864, degreeTerms% "14164 1;14165 -1;37905 -1;38682 -1;44025 -1;45039 -1;39617 -1;41739 -1;45353 -1;45572 -1;39646 -1;41750 -1;45363 -1;45583 -1;42406 -1;43027 -1;46267 -1;46341 -1;44357 -1;45709 -1;45843 -1;45999 -1;46469 -1;46530 -1;46688 -1;46804 -1;46463 -1;46541 -1;46711 -1;46816 -1;46908 -1;46996 -1;47073 -1;47135 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14165 B16320.0;37905 B16320.57;38682 B16320.58;44025 B16320.59;45039 B16320.60;39617 B16320.17;41739 B16320.18;45353 B16320.19;45572 B16320.20;39646 B16320.41;41750 B16320.42;45363 B16320.43;45583 B16320.44;42406 B16320.21;43027 B16320.22;46267 B16320.23;46341 B16320.24;44357 B16320.82;45709 B16320.68;45843 B16320.55;45999 B16320.56;46469 B16320.74;46530 B16320.26;46688 B16320.27;46804 B16320.28;46463 B16320.80;46541 B16320.46;46711 B16320.47;46816 B16320.48;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2084789) 67108864, degreeTerms% "14171 1;14176 -1;23138 -1;24071 -1;29605 -2;34325 -2;36118 -1;40299 -1;31592 -1;34532 -1;39723 -2;40779 -2;44538 -1;44736 -1;38691 -1;45040 -1;41788 -2;45589 -2;43045 -1;46344 -1;45686 -1;45979 -1;46531 -2;46805 -2;46997 -1;47136 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14176 B16320.0;23138 B16320.61;24071 B16320.62;29605 B16320.2;34325 B16320.4;29605 B16320.34;34325 B16320.36;36118 B16320.6;40299 B16320.8;31592 B16320.67;34532 B16320.52;39723 B16320.10;40779 B16320.12;39723 B16320.38;40779 B16320.40;44538 B16320.14;44736 B16320.16;38691 B16320.58;45040 B16320.60;41788 B16320.18;45589 B16320.83;41788 B16320.42;45589 B16320.84;43045 B16320.22;46344 B16320.85;45686 B16320.68;45979 B16320.56;46531 B16320.26;46805 B16320.28;46531 B16320.69;46805 B16320.70;46997 B16320.30;47136 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1202925) 67108864, degreeTerms% "14171 1;14175 -1;23410 -1;24071 -1;31889 -2;34325 -2;39874 -1;40299 -1;31966 -1;34532 -1;40164 -2;40779 -2;44656 -1;44736 -1;44026 -1;45040 -1;45389 -2;45589 -2;46290 -1;46344 -1;45823 -1;45979 -1;46689 -2;46805 -2;47074 -1;47136 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14175 B16320.0;23410 B16320.65;24071 B16320.62;31889 B16320.3;34325 B16320.4;31889 B16320.35;34325 B16320.36;39874 B16320.7;40299 B16320.8;31966 B16320.51;34532 B16320.52;40164 B16320.11;40779 B16320.12;40164 B16320.39;40779 B16320.40;44656 B16320.15;44736 B16320.16;44026 B16320.59;45040 B16320.60;45389 B16320.19;45589 B16320.83;45389 B16320.43;45589 B16320.84;46290 B16320.23;46344 B16320.85;45823 B16320.55;45979 B16320.56;46689 B16320.27;46805 B16320.28;46689 B16320.47;46805 B16320.70;47074 B16320.31;47136 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-537331) 33554432, degreeTerms% "14171 1;14174 -1;26968 -1;29605 -1;31889 -1;34325 -1;33929 -1;36118 -1;39874 -1;40299 -1;38766 -1;39723 -1;40164 -1;40779 -1;44252 -1;44538 -1;44656 -1;44736 -1;39690 -1;41788 -1;45389 -1;45589 -1;42448 -1;43045 -1;46290 -1;46344 -1;46472 -1;46531 -1;46689 -1;46805 -1;46909 -1;46997 -1;47074 -1;47136 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14174 B16320.66;26968 B16320.1;29605 B16320.2;31889 B16320.3;34325 B16320.4;33929 B16320.5;36118 B16320.6;39874 B16320.7;40299 B16320.8;38766 B16320.9;39723 B16320.10;40164 B16320.11;40779 B16320.12;44252 B16320.13;44538 B16320.14;44656 B16320.15;44736 B16320.16;39690 B16320.17;41788 B16320.18;45389 B16320.19;45589 B16320.83;42448 B16320.21;43045 B16320.22;46290 B16320.23;46344 B16320.85;46472 B16320.25;46531 B16320.26;46689 B16320.27;46805 B16320.28;46909 B16320.29;46997 B16320.30;47074 B16320.31;47136 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-537331) 33554432, degreeTerms% "14171 1;14174 -1;26968 -1;29605 -1;31889 -1;34325 -1;33929 -1;36118 -1;39874 -1;40299 -1;38766 -1;39723 -1;40164 -1;40779 -1;44252 -1;44538 -1;44656 -1;44736 -1;39690 -1;41788 -1;45389 -1;45589 -1;42448 -1;43045 -1;46290 -1;46344 -1;46472 -1;46531 -1;46689 -1;46805 -1;46909 -1;46997 -1;47074 -1;47136 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1098961) 67108864, degreeTerms% "14171 1;14173 -1;30776 -1;31592 -1;31966 -1;34532 -1;38766 -2;39723 -2;40164 -2;40779 -2;44252 -1;44538 -1;44656 -1;44736 -1;44339 -1;45686 -1;45823 -1;45979 -1;46472 -2;46531 -2;46689 -2;46805 -2;46909 -1;46997 -1;47074 -1;47136 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14173 B16320.0;30776 B16320.49;31592 B16320.67;31966 B16320.51;34532 B16320.52;38766 B16320.9;39723 B16320.10;40164 B16320.11;40779 B16320.12;38766 B16320.37;39723 B16320.38;40164 B16320.39;40779 B16320.40;44252 B16320.13;44538 B16320.14;44656 B16320.15;44736 B16320.16;44339 B16320.53;45686 B16320.68;45823 B16320.55;45979 B16320.56;46472 B16320.25;46531 B16320.26;46689 B16320.27;46805 B16320.28;46472 B16320.45;46531 B16320.69;46689 B16320.47;46805 B16320.70;46909 B16320.29;46997 B16320.30;47074 B16320.31;47136 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-302367) 16777216, degreeTerms% "14171 1;14172 -1;37911 -1;38691 -1;44026 -1;45040 -1;39690 -2;41788 -2;45389 -2;45589 -2;42448 -1;43045 -1;46290 -1;46344 -1;44339 -1;45686 -1;45823 -1;45979 -1;46472 -2;46531 -2;46689 -2;46805 -2;46909 -1;46997 -1;47074 -1;47136 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14172 B16320.0;37911 B16320.57;38691 B16320.58;44026 B16320.59;45040 B16320.60;39690 B16320.17;41788 B16320.18;45389 B16320.19;45589 B16320.83;39690 B16320.41;41788 B16320.42;45389 B16320.43;45589 B16320.84;42448 B16320.21;43045 B16320.22;46290 B16320.23;46344 B16320.85;44339 B16320.53;45686 B16320.68;45823 B16320.55;45979 B16320.56;46472 B16320.25;46531 B16320.26;46689 B16320.27;46805 B16320.28;46472 B16320.45;46531 B16320.69;46689 B16320.47;46805 B16320.70;46909 B16320.29;46997 B16320.30;47074 B16320.31;47136 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16368
end
