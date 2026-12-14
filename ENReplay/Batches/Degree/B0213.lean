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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13632
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P022
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (180889) 67108864, degreeTerms% "11655 1;11659 -1;19857 -1;20787 -1;21356 -1;21505 -1;29599 -2;30277 -2;34305 -2;34647 -2;37778 -1;37840 -1;40773 -1;40874 -1;35408 -1;35616 -1;36348 -1;36641 -1;41747 -2;41878 -2;42685 -2;42837 -2;43217 -1;43336 -1;43451 -1;43501 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11659 B13632.0;19857 B13632.1;20787 B13632.2;21356 B13632.3;21505 B13632.4;29599 B13632.5;30277 B13632.6;34305 B13632.7;34647 B13632.8;29599 B13632.9;30277 B13632.10;34305 B13632.11;34647 B13632.12;37778 B13632.13;37840 B13632.14;40773 B13632.15;40874 B13632.16;35408 B13632.17;35616 B13632.18;36348 B13632.19;36641 B13632.20;41747 B13632.21;41878 B13632.22;42685 B13632.23;42837 B13632.24;41747 B13632.25;41878 B13632.26;42685 B13632.27;42837 B13632.28;43217 B13632.29;43336 B13632.30;43451 B13632.31;43501 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-122721) 16777216, degreeTerms% "11655 1;11658 -1;20996 -1;21356 -2;21505 -1;33890 -2;34305 -4;34647 -2;40594 -1;40773 -2;40874 -1;35961 -1;36348 -2;36641 -1;42403 -2;42685 -4;42837 -2;43398 -1;43451 -2;43501 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11658 B13632.33;20996 B13632.34;21356 B13632.3;21356 B13632.35;21505 B13632.4;33890 B13632.36;34305 B13632.7;34305 B13632.37;34647 B13632.8;33890 B13632.38;34305 B13632.11;34305 B13632.39;34647 B13632.12;40594 B13632.40;40773 B13632.15;40773 B13632.41;40874 B13632.16;35961 B13632.42;36348 B13632.19;36348 B13632.43;36641 B13632.20;42403 B13632.44;42685 B13632.23;42685 B13632.45;42837 B13632.24;42403 B13632.46;42685 B13632.27;42685 B13632.47;42837 B13632.28;43398 B13632.48;43451 B13632.31;43451 B13632.49;43501 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2009) 67108864, degreeTerms% "11655 1;11657 -1;28979 -1;29599 -2;30277 -1;33890 -1;34305 -2;34647 -1;37531 -1;37778 -2;37840 -1;40594 -1;40773 -2;40874 -1;41504 -1;41747 -2;41878 -1;42403 -1;42685 -2;42837 -1;43097 -1;43217 -2;43336 -1;43398 -1;43451 -2;43501 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11657 B13632.50;28979 B13632.51;29599 B13632.5;29599 B13632.52;30277 B13632.6;33890 B13632.36;34305 B13632.7;34305 B13632.37;34647 B13632.8;37531 B13632.53;37778 B13632.13;37778 B13632.54;37840 B13632.14;40594 B13632.40;40773 B13632.15;40773 B13632.41;40874 B13632.16;41504 B13632.55;41747 B13632.21;41747 B13632.56;41878 B13632.22;42403 B13632.44;42685 B13632.23;42685 B13632.45;42837 B13632.24;43097 B13632.57;43217 B13632.29;43217 B13632.58;43336 B13632.30;43398 B13632.48;43451 B13632.31;43451 B13632.49;43501 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2009) 67108864, degreeTerms% "11655 1;11657 -1;28979 -1;29599 -2;30277 -1;33890 -1;34305 -2;34647 -1;37531 -1;37778 -2;37840 -1;40594 -1;40773 -2;40874 -1;41504 -1;41747 -2;41878 -1;42403 -1;42685 -2;42837 -1;43097 -1;43217 -2;43336 -1;43398 -1;43451 -2;43501 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-9747) 524288, degreeTerms% "11655 1;11656 -1;35172 -1;35408 -2;35616 -1;35961 -1;36348 -2;36641 -1;41504 -2;41747 -4;41878 -2;42403 -2;42685 -4;42837 -2;43097 -1;43217 -2;43336 -1;43398 -1;43451 -2;43501 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11656 B13632.33;35172 B13632.59;35408 B13632.17;35408 B13632.60;35616 B13632.18;35961 B13632.42;36348 B13632.19;36348 B13632.43;36641 B13632.20;41504 B13632.55;41747 B13632.21;41747 B13632.56;41878 B13632.22;42403 B13632.44;42685 B13632.23;42685 B13632.45;42837 B13632.24;41504 B13632.61;41747 B13632.25;41747 B13632.62;41878 B13632.26;42403 B13632.46;42685 B13632.27;42685 B13632.47;42837 B13632.28;43097 B13632.57;43217 B13632.29;43217 B13632.58;43336 B13632.30;43398 B13632.48;43451 B13632.31;43451 B13632.49;43501 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-543667) 67108864, degreeTerms% "11660 1;11666 -1;19858 -1;20788 -1;21359 -1;21506 -1;29598 -1;30278 -1;34306 -1;34648 -1;29600 -1;30280 -1;34307 -1;34649 -1;37777 -1;37842 -1;40774 -1;40876 -1;35410 -1;35618 -1;36352 -1;36644 -1;41748 -1;41880 -1;42686 -1;42839 -1;41750 -1;41882 -1;42688 -1;42841 -1;43218 -1;43337 -1;43452 -1;43502 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11666 B13632.33;19858 B13632.1;20788 B13632.2;21359 B13632.3;21506 B13632.4;29598 B13632.5;30278 B13632.6;34306 B13632.7;34648 B13632.8;29600 B13632.9;30280 B13632.10;34307 B13632.11;34649 B13632.12;37777 B13632.13;37842 B13632.14;40774 B13632.15;40876 B13632.16;35410 B13632.17;35618 B13632.18;36352 B13632.19;36644 B13632.20;41748 B13632.21;41880 B13632.22;42686 B13632.23;42839 B13632.24;41750 B13632.25;41882 B13632.26;42688 B13632.27;42841 B13632.28;43218 B13632.29;43337 B13632.30;43452 B13632.31;43502 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-483621) 67108864, degreeTerms% "11660 1;11665 -1;19865 -1;20788 -1;21364 -1;21506 -1;29588 -1;30278 -1;34317 -1;34648 -1;29609 -1;30280 -1;34338 -1;34649 -1;37768 -1;37842 -1;40791 -1;40876 -1;35430 -1;35618 -1;36365 -1;36644 -1;41770 -1;41880 -1;42710 -1;42839 -1;41789 -1;41882 -1;42731 -1;42841 -1;43226 -1;43337 -1;43458 -1;43502 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11665 B13632.33;19865 B13632.63;20788 B13632.2;21364 B13632.64;21506 B13632.4;29588 B13632.52;30278 B13632.6;34317 B13632.37;34648 B13632.8;29609 B13632.65;30280 B13632.10;34338 B13632.39;34649 B13632.12;37768 B13632.54;37842 B13632.14;40791 B13632.41;40876 B13632.16;35430 B13632.60;35618 B13632.18;36365 B13632.66;36644 B13632.20;41770 B13632.56;41880 B13632.22;42710 B13632.45;42839 B13632.24;41789 B13632.62;41882 B13632.26;42731 B13632.47;42841 B13632.28;43226 B13632.58;43337 B13632.30;43458 B13632.49;43502 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-107097) 16777216, degreeTerms% "11660 1;11664 -1;21002 -1;21359 -1;21364 -1;21506 -1;33891 -1;34306 -1;34317 -1;34648 -1;33892 -1;34307 -1;34338 -1;34649 -1;40595 -1;40774 -1;40791 -1;40876 -1;35968 -1;36352 -1;36365 -1;36644 -1;42404 -1;42686 -1;42710 -1;42839 -1;42406 -1;42688 -1;42731 -1;42841 -1;43399 -1;43452 -1;43458 -1;43502 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11664 B13632.33;21002 B13632.34;21359 B13632.3;21364 B13632.64;21506 B13632.4;33891 B13632.36;34306 B13632.7;34317 B13632.37;34648 B13632.8;33892 B13632.38;34307 B13632.11;34338 B13632.39;34649 B13632.12;40595 B13632.40;40774 B13632.15;40791 B13632.41;40876 B13632.16;35968 B13632.42;36352 B13632.19;36365 B13632.66;36644 B13632.20;42404 B13632.44;42686 B13632.23;42710 B13632.45;42839 B13632.24;42406 B13632.46;42688 B13632.27;42731 B13632.47;42841 B13632.28;43399 B13632.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-444155) 67108864, degreeTerms% "11660 1;11663 -1;28970 -1;29598 -1;29588 -1;30278 -1;33891 -1;34306 -1;34317 -1;34648 -1;37523 -1;37777 -1;37768 -1;37842 -1;40595 -1;40774 -1;40791 -1;40876 -1;41505 -1;41748 -1;41770 -1;41880 -1;42404 -1;42686 -1;42710 -1;42839 -1;43098 -1;43218 -1;43226 -1;43337 -1;43399 -1;43452 -1;43458 -1;43502 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11663 B13632.33;28970 B13632.67;29598 B13632.5;29588 B13632.52;30278 B13632.6;33891 B13632.36;34306 B13632.7;34317 B13632.37;34648 B13632.8;37523 B13632.68;37777 B13632.13;37768 B13632.54;37842 B13632.14;40595 B13632.40;40774 B13632.15;40791 B13632.41;40876 B13632.16;41505 B13632.55;41748 B13632.21;41770 B13632.56;41880 B13632.22;42404 B13632.44;42686 B13632.23;42710 B13632.45;42839 B13632.24;43098 B13632.57;43218 B13632.29;43226 B13632.58;43337 B13632.30;43399 B13632.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1005037) 67108864, degreeTerms% "11660 1;11662 -1;28980 -1;29600 -1;29609 -1;30280 -1;33892 -1;34307 -1;34338 -1;34649 -1;37523 -1;37777 -1;37768 -1;37842 -1;40595 -1;40774 -1;40791 -1;40876 -1;41507 -1;41750 -1;41789 -1;41882 -1;42406 -1;42688 -1;42731 -1;42841 -1;43098 -1;43218 -1;43226 -1;43337 -1;43399 -1;43452 -1;43458 -1;43502 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11662 B13632.33;28980 B13632.69;29600 B13632.9;29609 B13632.65;30280 B13632.10;33892 B13632.38;34307 B13632.11;34338 B13632.39;34649 B13632.12;37523 B13632.68;37777 B13632.13;37768 B13632.54;37842 B13632.14;40595 B13632.40;40774 B13632.15;40791 B13632.41;40876 B13632.16;41507 B13632.61;41750 B13632.25;41789 B13632.62;41882 B13632.26;42406 B13632.46;42688 B13632.27;42731 B13632.47;42841 B13632.28;43098 B13632.57;43218 B13632.29;43226 B13632.58;43337 B13632.30;43399 B13632.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-367231) 16777216, degreeTerms% "11660 1;11661 -1;35174 -1;35410 -1;35430 -1;35618 -1;35968 -1;36352 -1;36365 -1;36644 -1;41505 -1;41748 -1;41770 -1;41880 -1;42404 -1;42686 -1;42710 -1;42839 -1;41507 -1;41750 -1;41789 -1;41882 -1;42406 -1;42688 -1;42731 -1;42841 -1;43098 -1;43218 -1;43226 -1;43337 -1;43399 -1;43452 -1;43458 -1;43502 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11661 B13632.33;35174 B13632.59;35410 B13632.17;35430 B13632.60;35618 B13632.18;35968 B13632.42;36352 B13632.19;36365 B13632.66;36644 B13632.20;41505 B13632.55;41748 B13632.21;41770 B13632.56;41880 B13632.22;42404 B13632.44;42686 B13632.23;42710 B13632.45;42839 B13632.24;41507 B13632.61;41750 B13632.25;41789 B13632.62;41882 B13632.26;42406 B13632.46;42688 B13632.27;42731 B13632.47;42841 B13632.28;43098 B13632.57;43218 B13632.29;43226 B13632.58;43337 B13632.30;43399 B13632.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1183639) 67108864, degreeTerms% "11667 1;11672 -1;19859 -1;20789 -1;21360 -1;21507 -1;29601 -2;30281 -2;34308 -2;34650 -2;37779 -1;37843 -1;40775 -1;40877 -1;35409 -1;35617 -1;36351 -1;36643 -1;41749 -2;41881 -2;42687 -2;42840 -2;43219 -1;43338 -1;43453 -1;43503 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11672 B13632.33;19859 B13632.1;20789 B13632.2;21360 B13632.3;21507 B13632.4;29601 B13632.5;30281 B13632.6;34308 B13632.7;34650 B13632.8;29601 B13632.9;30281 B13632.10;34308 B13632.11;34650 B13632.12;37779 B13632.13;37843 B13632.14;40775 B13632.15;40877 B13632.16;35409 B13632.17;35617 B13632.18;36351 B13632.19;36643 B13632.20;41749 B13632.21;41881 B13632.22;42687 B13632.23;42840 B13632.24;41749 B13632.25;41881 B13632.26;42687 B13632.27;42840 B13632.28;43219 B13632.29;43338 B13632.30;43453 B13632.31;43503 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-654823) 67108864, degreeTerms% "11667 1;11671 -1;19873 -1;20789 -1;21370 -1;21507 -1;29626 -2;30281 -2;34347 -2;34650 -2;37791 -1;37843 -1;40801 -1;40877 -1;35416 -1;35617 -1;36357 -1;36643 -1;41780 -2;41881 -2;42721 -2;42840 -2;43236 -1;43338 -1;43465 -1;43503 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11671 B13632.33;19873 B13632.63;20789 B13632.2;21370 B13632.35;21507 B13632.4;29626 B13632.52;30281 B13632.6;34347 B13632.37;34650 B13632.8;29626 B13632.65;30281 B13632.10;34347 B13632.39;34650 B13632.12;37791 B13632.54;37843 B13632.14;40801 B13632.41;40877 B13632.16;35416 B13632.60;35617 B13632.18;36357 B13632.43;36643 B13632.20;41780 B13632.56;41881 B13632.22;42721 B13632.45;42840 B13632.24;41780 B13632.62;41881 B13632.26;42721 B13632.47;42840 B13632.28;43236 B13632.58;43338 B13632.30;43465 B13632.49;43503 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-75129) 4194304, degreeTerms% "11667 1;11670 -1;21003 -1;21360 -1;21370 -1;21507 -1;33893 -2;34308 -2;34347 -2;34650 -2;40596 -1;40775 -1;40801 -1;40877 -1;35967 -1;36351 -1;36357 -1;36643 -1;42405 -2;42687 -2;42721 -2;42840 -2;43400 -1;43453 -1;43465 -1;43503 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11670 B13632.33;21003 B13632.34;21360 B13632.3;21370 B13632.35;21507 B13632.4;33893 B13632.36;34308 B13632.7;34347 B13632.37;34650 B13632.8;33893 B13632.38;34308 B13632.11;34347 B13632.39;34650 B13632.12;40596 B13632.40;40775 B13632.15;40801 B13632.41;40877 B13632.16;35967 B13632.42;36351 B13632.19;36357 B13632.43;36643 B13632.20;42405 B13632.44;42687 B13632.23;42721 B13632.45;42840 B13632.24;42405 B13632.46;42687 B13632.27;42721 B13632.47;42840 B13632.28;43400 B13632.48;43453 B13632.31;43465 B13632.49;43503 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-93783) 8388608, degreeTerms% "11667 1;11669 -1;28981 -1;29601 -1;29626 -1;30281 -1;33893 -1;34308 -1;34347 -1;34650 -1;37532 -1;37779 -1;37791 -1;37843 -1;40596 -1;40775 -1;40801 -1;40877 -1;41506 -1;41749 -1;41780 -1;41881 -1;42405 -1;42687 -1;42721 -1;42840 -1;43099 -1;43219 -1;43236 -1;43338 -1;43400 -1;43453 -1;43465 -1;43503 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11669 B13632.50;28981 B13632.51;29601 B13632.5;29626 B13632.52;30281 B13632.6;33893 B13632.36;34308 B13632.7;34347 B13632.37;34650 B13632.8;37532 B13632.53;37779 B13632.13;37791 B13632.54;37843 B13632.14;40596 B13632.40;40775 B13632.15;40801 B13632.41;40877 B13632.16;41506 B13632.55;41749 B13632.21;41780 B13632.56;41881 B13632.22;42405 B13632.44;42687 B13632.23;42721 B13632.45;42840 B13632.24;43099 B13632.57;43219 B13632.29;43236 B13632.58;43338 B13632.30;43400 B13632.48;43453 B13632.31;43465 B13632.49;43503 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-93783) 8388608, degreeTerms% "11667 1;11669 -1;28981 -1;29601 -1;29626 -1;30281 -1;33893 -1;34308 -1;34347 -1;34650 -1;37532 -1;37779 -1;37791 -1;37843 -1;40596 -1;40775 -1;40801 -1;40877 -1;41506 -1;41749 -1;41780 -1;41881 -1;42405 -1;42687 -1;42721 -1;42840 -1;43099 -1;43219 -1;43236 -1;43338 -1;43400 -1;43453 -1;43465 -1;43503 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-223515) 67108864, degreeTerms% "11667 1;11668 -1;35173 -1;35409 -1;35416 -1;35617 -1;35967 -1;36351 -1;36357 -1;36643 -1;41506 -2;41749 -2;41780 -2;41881 -2;42405 -2;42687 -2;42721 -2;42840 -2;43099 -1;43219 -1;43236 -1;43338 -1;43400 -1;43453 -1;43465 -1;43503 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11668 B13632.33;35173 B13632.59;35409 B13632.17;35416 B13632.60;35617 B13632.18;35967 B13632.42;36351 B13632.19;36357 B13632.43;36643 B13632.20;41506 B13632.55;41749 B13632.21;41780 B13632.56;41881 B13632.22;42405 B13632.44;42687 B13632.23;42721 B13632.45;42840 B13632.24;41506 B13632.61;41749 B13632.25;41780 B13632.62;41881 B13632.26;42405 B13632.46;42687 B13632.27;42721 B13632.47;42840 B13632.28;43099 B13632.57;43219 B13632.29;43236 B13632.58;43338 B13632.30;43400 B13632.48;43453 B13632.31;43465 B13632.49;43503 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-518179) 33554432, degreeTerms% "11673 1;11679 -1;19860 -1;20790 -1;21357 -1;21508 -1;29602 -1;30282 -1;34309 -1;34651 -1;29604 -1;30283 -1;34311 -1;34652 -1;37780 -1;37844 -1;40777 -1;40879 -1;35411 -1;35619 -1;36350 -1;36646 -1;41751 -1;41883 -1;42690 -1;42843 -1;41752 -1;41884 -1;42691 -1;42844 -1;43222 -1;43341 -1;43454 -1;43504 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11679 B13632.33;19860 B13632.1;20790 B13632.2;21357 B13632.3;21508 B13632.4;29602 B13632.5;30282 B13632.6;34309 B13632.7;34651 B13632.8;29604 B13632.9;30283 B13632.10;34311 B13632.11;34652 B13632.12;37780 B13632.13;37844 B13632.14;40777 B13632.15;40879 B13632.16;35411 B13632.17;35619 B13632.18;36350 B13632.19;36646 B13632.20;41751 B13632.21;41883 B13632.22;42690 B13632.23;42843 B13632.24;41752 B13632.25;41884 B13632.26;42691 B13632.27;42844 B13632.28;43222 B13632.29;43341 B13632.30;43454 B13632.31;43504 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-525501) 33554432, degreeTerms% "11673 1;11678 -1;19885 -1;20790 -1;21376 -1;21508 -1;29642 -1;30282 -1;34359 -1;34651 -1;29644 -1;30283 -1;34361 -1;34652 -1;37805 -1;37844 -1;40811 -1;40879 -1;35440 -1;35619 -1;36372 -1;36646 -1;41801 -1;41883 -1;42745 -1;42843 -1;41802 -1;41884 -1;42746 -1;42844 -1;43247 -1;43341 -1;43475 -1;43504 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11678 B13632.33;19885 B13632.63;20790 B13632.2;21376 B13632.35;21508 B13632.4;29642 B13632.52;30282 B13632.6;34359 B13632.37;34651 B13632.8;29644 B13632.65;30283 B13632.10;34361 B13632.39;34652 B13632.12;37805 B13632.54;37844 B13632.14;40811 B13632.41;40879 B13632.16;35440 B13632.60;35619 B13632.18;36372 B13632.43;36646 B13632.20;41801 B13632.56;41883 B13632.22;42745 B13632.45;42843 B13632.24;41802 B13632.62;41884 B13632.26;42746 B13632.47;42844 B13632.28;43247 B13632.58;43341 B13632.30;43475 B13632.49;43504 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-494335) 33554432, degreeTerms% "11673 1;11677 -1;20997 -1;21357 -1;21376 -1;21508 -1;33894 -1;34309 -1;34359 -1;34651 -1;33896 -1;34311 -1;34361 -1;34652 -1;40598 -1;40777 -1;40811 -1;40879 -1;35963 -1;36350 -1;36372 -1;36646 -1;42408 -1;42690 -1;42745 -1;42843 -1;42409 -1;42691 -1;42746 -1;42844 -1;43404 -1;43454 -1;43475 -1;43504 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11677 B13632.33;20997 B13632.34;21357 B13632.3;21376 B13632.35;21508 B13632.4;33894 B13632.36;34309 B13632.7;34359 B13632.37;34651 B13632.8;33896 B13632.38;34311 B13632.11;34361 B13632.39;34652 B13632.12;40598 B13632.40;40777 B13632.15;40811 B13632.41;40879 B13632.16;35963 B13632.42;36350 B13632.19;36372 B13632.43;36646 B13632.20;42408 B13632.44;42690 B13632.23;42745 B13632.45;42843 B13632.24;42409 B13632.46;42691 B13632.27;42746 B13632.47;42844 B13632.28;43404 B13632.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-873085) 67108864, degreeTerms% "11673 1;11676 -1;28982 -1;29602 -1;29642 -1;30282 -1;33894 -1;34309 -1;34359 -1;34651 -1;37533 -1;37780 -1;37805 -1;37844 -1;40598 -1;40777 -1;40811 -1;40879 -1;41508 -1;41751 -1;41801 -1;41883 -1;42408 -1;42690 -1;42745 -1;42843 -1;43102 -1;43222 -1;43247 -1;43341 -1;43404 -1;43454 -1;43475 -1;43504 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11676 B13632.33;28982 B13632.51;29602 B13632.5;29642 B13632.52;30282 B13632.6;33894 B13632.36;34309 B13632.7;34359 B13632.37;34651 B13632.8;37533 B13632.53;37780 B13632.13;37805 B13632.54;37844 B13632.14;40598 B13632.40;40777 B13632.15;40811 B13632.41;40879 B13632.16;41508 B13632.55;41751 B13632.21;41801 B13632.56;41883 B13632.22;42408 B13632.44;42690 B13632.23;42745 B13632.45;42843 B13632.24;43102 B13632.57;43222 B13632.29;43247 B13632.58;43341 B13632.30;43404 B13632.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-149755) 8388608, degreeTerms% "11673 1;11675 -1;28984 -1;29604 -1;29644 -1;30283 -1;33896 -1;34311 -1;34361 -1;34652 -1;37533 -1;37780 -1;37805 -1;37844 -1;40598 -1;40777 -1;40811 -1;40879 -1;41509 -1;41752 -1;41802 -1;41884 -1;42409 -1;42691 -1;42746 -1;42844 -1;43102 -1;43222 -1;43247 -1;43341 -1;43404 -1;43454 -1;43475 -1;43504 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11675 B13632.33;28984 B13632.69;29604 B13632.9;29644 B13632.65;30283 B13632.10;33896 B13632.38;34311 B13632.11;34361 B13632.39;34652 B13632.12;37533 B13632.53;37780 B13632.13;37805 B13632.54;37844 B13632.14;40598 B13632.40;40777 B13632.15;40811 B13632.41;40879 B13632.16;41509 B13632.61;41752 B13632.25;41802 B13632.62;41884 B13632.26;42409 B13632.46;42691 B13632.27;42746 B13632.47;42844 B13632.28;43102 B13632.57;43222 B13632.29;43247 B13632.58;43341 B13632.30;43404 B13632.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-414765) 16777216, degreeTerms% "11673 1;11674 -1;35175 -1;35411 -1;35440 -1;35619 -1;35963 -1;36350 -1;36372 -1;36646 -1;41508 -1;41751 -1;41801 -1;41883 -1;42408 -1;42690 -1;42745 -1;42843 -1;41509 -1;41752 -1;41802 -1;41884 -1;42409 -1;42691 -1;42746 -1;42844 -1;43102 -1;43222 -1;43247 -1;43341 -1;43404 -1;43454 -1;43475 -1;43504 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11674 B13632.33;35175 B13632.59;35411 B13632.17;35440 B13632.60;35619 B13632.18;35963 B13632.42;36350 B13632.19;36372 B13632.43;36646 B13632.20;41508 B13632.55;41751 B13632.21;41801 B13632.56;41883 B13632.22;42408 B13632.44;42690 B13632.23;42745 B13632.45;42843 B13632.24;41509 B13632.61;41752 B13632.25;41802 B13632.62;41884 B13632.26;42409 B13632.46;42691 B13632.27;42746 B13632.47;42844 B13632.28;43102 B13632.57;43222 B13632.29;43247 B13632.58;43341 B13632.30;43404 B13632.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1836667) 67108864, degreeTerms% "11680 1;11686 -1;19861 -1;20791 -1;21361 -1;21509 -1;29582 -1;30272 -1;34313 -1;34654 -1;29605 -1;30285 -1;34336 -1;34666 -1;37761 -1;37836 -1;40788 -1;40881 -1;35428 -1;35629 -1;36363 -1;36664 -1;41767 -1;41887 -1;42707 -1;42847 -1;41788 -1;41893 -1;42730 -1;42854 -1;43223 -1;43342 -1;43455 -1;43505 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11686 B13632.33;19861 B13632.1;20791 B13632.2;21361 B13632.70;21509 B13632.4;29582 B13632.5;30272 B13632.71;34313 B13632.7;34654 B13632.8;29605 B13632.9;30285 B13632.72;34336 B13632.11;34666 B13632.12;37761 B13632.13;37836 B13632.73;40788 B13632.15;40881 B13632.16;35428 B13632.17;35629 B13632.18;36363 B13632.74;36664 B13632.20;41767 B13632.21;41887 B13632.22;42707 B13632.23;42847 B13632.24;41788 B13632.25;41893 B13632.75;42730 B13632.27;42854 B13632.76;43223 B13632.29;43342 B13632.30;43455 B13632.31;43505 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1667833) 67108864, degreeTerms% "11680 1;11685 -1;19886 -1;20791 -1;21378 -1;21509 -1;29632 -1;30272 -1;34363 -1;34654 -1;29645 -1;30285 -1;34370 -1;34666 -1;37795 -1;37836 -1;40813 -1;40881 -1;35446 -1;35629 -1;36379 -1;36664 -1;41805 -1;41887 -1;42749 -1;42847 -1;41818 -1;41893 -1;42764 -1;42854 -1;43248 -1;43342 -1;43476 -1;43505 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11685 B13632.33;19886 B13632.63;20791 B13632.2;21378 B13632.64;21509 B13632.4;29632 B13632.52;30272 B13632.71;34363 B13632.37;34654 B13632.8;29645 B13632.65;30285 B13632.72;34370 B13632.39;34666 B13632.12;37795 B13632.54;37836 B13632.73;40813 B13632.41;40881 B13632.16;35446 B13632.60;35629 B13632.18;36379 B13632.66;36664 B13632.20;41805 B13632.56;41887 B13632.22;42749 B13632.45;42847 B13632.24;41818 B13632.62;41893 B13632.75;42764 B13632.47;42854 B13632.76;43248 B13632.58;43342 B13632.30;43476 B13632.49;43505 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-236063) 8388608, degreeTerms% "11680 1;11684 -1;21018 -1;21361 -1;21378 -1;21509 -1;33898 -1;34313 -1;34363 -1;34654 -1;33908 -1;34336 -1;34370 -1;34666 -1;40600 -1;40788 -1;40813 -1;40881 -1;35992 -1;36363 -1;36379 -1;36664 -1;42412 -1;42707 -1;42749 -1;42847 -1;42432 -1;42730 -1;42764 -1;42854 -1;43405 -1;43455 -1;43476 -1;43505 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11684 B13632.33;21018 B13632.34;21361 B13632.70;21378 B13632.64;21509 B13632.4;33898 B13632.36;34313 B13632.7;34363 B13632.37;34654 B13632.8;33908 B13632.38;34336 B13632.11;34370 B13632.39;34666 B13632.12;40600 B13632.40;40788 B13632.15;40813 B13632.41;40881 B13632.16;35992 B13632.42;36363 B13632.74;36379 B13632.66;36664 B13632.20;42412 B13632.44;42707 B13632.23;42749 B13632.45;42847 B13632.24;42432 B13632.46;42730 B13632.27;42764 B13632.47;42854 B13632.76;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-724183) 33554432, degreeTerms% "11680 1;11683 -1;28965 -1;29582 -1;29632 -1;30272 -1;33898 -1;34313 -1;34363 -1;34654 -1;37517 -1;37761 -1;37795 -1;37836 -1;40600 -1;40788 -1;40813 -1;40881 -1;41512 -1;41767 -1;41805 -1;41887 -1;42412 -1;42707 -1;42749 -1;42847 -1;43103 -1;43223 -1;43248 -1;43342 -1;43405 -1;43455 -1;43476 -1;43505 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11683 B13632.33;28965 B13632.51;29582 B13632.5;29632 B13632.52;30272 B13632.71;33898 B13632.36;34313 B13632.7;34363 B13632.37;34654 B13632.8;37517 B13632.53;37761 B13632.13;37795 B13632.54;37836 B13632.73;40600 B13632.40;40788 B13632.15;40813 B13632.41;40881 B13632.16;41512 B13632.55;41767 B13632.21;41805 B13632.56;41887 B13632.22;42412 B13632.44;42707 B13632.23;42749 B13632.45;42847 B13632.24;43103 B13632.57;43223 B13632.29;43248 B13632.58;43342 B13632.30;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-209361) 8388608, degreeTerms% "11680 1;11682 -1;28985 -1;29605 -1;29645 -1;30285 -1;33908 -1;34336 -1;34370 -1;34666 -1;37517 -1;37761 -1;37795 -1;37836 -1;40600 -1;40788 -1;40813 -1;40881 -1;41530 -1;41788 -1;41818 -1;41893 -1;42432 -1;42730 -1;42764 -1;42854 -1;43103 -1;43223 -1;43248 -1;43342 -1;43405 -1;43455 -1;43476 -1;43505 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11682 B13632.33;28985 B13632.69;29605 B13632.9;29645 B13632.65;30285 B13632.72;33908 B13632.38;34336 B13632.11;34370 B13632.39;34666 B13632.12;37517 B13632.53;37761 B13632.13;37795 B13632.54;37836 B13632.73;40600 B13632.40;40788 B13632.15;40813 B13632.41;40881 B13632.16;41530 B13632.61;41788 B13632.25;41818 B13632.62;41893 B13632.75;42432 B13632.46;42730 B13632.27;42764 B13632.47;42854 B13632.76;43103 B13632.57;43223 B13632.29;43248 B13632.58;43342 B13632.30;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-805345) 33554432, degreeTerms% "11680 1;11681 -1;35183 -1;35428 -1;35446 -1;35629 -1;35992 -1;36363 -1;36379 -1;36664 -1;41512 -1;41767 -1;41805 -1;41887 -1;42412 -1;42707 -1;42749 -1;42847 -1;41530 -1;41788 -1;41818 -1;41893 -1;42432 -1;42730 -1;42764 -1;42854 -1;43103 -1;43223 -1;43248 -1;43342 -1;43405 -1;43455 -1;43476 -1;43505 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11681 B13632.33;35183 B13632.59;35428 B13632.17;35446 B13632.60;35629 B13632.18;35992 B13632.42;36363 B13632.74;36379 B13632.66;36664 B13632.20;41512 B13632.55;41767 B13632.21;41805 B13632.56;41887 B13632.22;42412 B13632.44;42707 B13632.23;42749 B13632.45;42847 B13632.24;41530 B13632.61;41788 B13632.25;41818 B13632.62;41893 B13632.75;42432 B13632.46;42730 B13632.27;42764 B13632.47;42854 B13632.76;43103 B13632.57;43223 B13632.29;43248 B13632.58;43342 B13632.30;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1210509) 33554432, degreeTerms% "11687 1;11692 -1;19862 -1;20792 -1;21362 -1;21510 -1;29584 -2;30274 -2;34315 -2;34656 -2;37762 -1;37837 -1;40789 -1;40882 -1;35429 -1;35630 -1;36364 -1;36665 -1;41769 -2;41888 -2;42709 -2;42848 -2;43224 -1;43343 -1;43456 -1;43506 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11692 B13632.33;19862 B13632.1;20792 B13632.2;21362 B13632.70;21510 B13632.4;29584 B13632.5;30274 B13632.71;34315 B13632.7;34656 B13632.8;29584 B13632.9;30274 B13632.72;34315 B13632.11;34656 B13632.12;37762 B13632.13;37837 B13632.73;40789 B13632.15;40882 B13632.16;35429 B13632.17;35630 B13632.18;36364 B13632.74;36665 B13632.20;41769 B13632.21;41888 B13632.77;42709 B13632.23;42848 B13632.78;41769 B13632.25;41888 B13632.75;42709 B13632.27;42848 B13632.76;43224 B13632.29;43343 B13632.30;43456 B13632.31;43506 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2172645) 67108864, degreeTerms% "11687 1;11691 -1;19887 -1;20792 -1;21379 -1;21510 -1;29634 -2;30274 -2;34364 -2;34656 -2;37796 -1;37837 -1;40814 -1;40882 -1;35447 -1;35630 -1;36380 -1;36665 -1;41807 -2;41888 -2;42751 -2;42848 -2;43249 -1;43343 -1;43477 -1;43506 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11691 B13632.33;19887 B13632.63;20792 B13632.2;21379 B13632.64;21510 B13632.4;29634 B13632.52;30274 B13632.71;34364 B13632.37;34656 B13632.8;29634 B13632.65;30274 B13632.72;34364 B13632.39;34656 B13632.12;37796 B13632.54;37837 B13632.73;40814 B13632.41;40882 B13632.16;35447 B13632.60;35630 B13632.18;36380 B13632.66;36665 B13632.20;41807 B13632.56;41888 B13632.77;42751 B13632.45;42848 B13632.78;41807 B13632.62;41888 B13632.75;42751 B13632.47;42848 B13632.76;43249 B13632.58;43343 B13632.30;43477 B13632.49;43506 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-584049) 16777216, degreeTerms% "11687 1;11690 -1;21019 -1;21362 -1;21379 -1;21510 -1;33899 -2;34315 -2;34364 -2;34656 -2;40601 -1;40789 -1;40814 -1;40882 -1;35993 -1;36364 -1;36380 -1;36665 -1;42414 -2;42709 -2;42751 -2;42848 -2;43406 -1;43456 -1;43477 -1;43506 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11690 B13632.33;21019 B13632.34;21362 B13632.70;21379 B13632.64;21510 B13632.4;33899 B13632.36;34315 B13632.7;34364 B13632.37;34656 B13632.8;33899 B13632.38;34315 B13632.11;34364 B13632.39;34656 B13632.12;40601 B13632.40;40789 B13632.15;40814 B13632.41;40882 B13632.16;35993 B13632.42;36364 B13632.74;36380 B13632.66;36665 B13632.20;42414 B13632.44;42709 B13632.23;42751 B13632.45;42848 B13632.78;42414 B13632.46;42709 B13632.27;42751 B13632.47;42848 B13632.76;43406 B13632.48;43456 B13632.31;43477 B13632.49;43506 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-703315) 33554432, degreeTerms% "11687 1;11689 -1;28967 -1;29584 -1;29634 -1;30274 -1;33899 -1;34315 -1;34364 -1;34656 -1;37518 -1;37762 -1;37796 -1;37837 -1;40601 -1;40789 -1;40814 -1;40882 -1;41514 -1;41769 -1;41807 -1;41888 -1;42414 -1;42709 -1;42751 -1;42848 -1;43104 -1;43224 -1;43249 -1;43343 -1;43406 -1;43456 -1;43477 -1;43506 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11689 B13632.50;28967 B13632.51;29584 B13632.5;29634 B13632.52;30274 B13632.71;33899 B13632.36;34315 B13632.7;34364 B13632.37;34656 B13632.8;37518 B13632.53;37762 B13632.13;37796 B13632.54;37837 B13632.73;40601 B13632.40;40789 B13632.15;40814 B13632.41;40882 B13632.16;41514 B13632.55;41769 B13632.21;41807 B13632.56;41888 B13632.77;42414 B13632.44;42709 B13632.23;42751 B13632.45;42848 B13632.78;43104 B13632.57;43224 B13632.29;43249 B13632.58;43343 B13632.30;43406 B13632.48;43456 B13632.31;43477 B13632.49;43506 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-703315) 33554432, degreeTerms% "11687 1;11689 -1;28967 -1;29584 -1;29634 -1;30274 -1;33899 -1;34315 -1;34364 -1;34656 -1;37518 -1;37762 -1;37796 -1;37837 -1;40601 -1;40789 -1;40814 -1;40882 -1;41514 -1;41769 -1;41807 -1;41888 -1;42414 -1;42709 -1;42751 -1;42848 -1;43104 -1;43224 -1;43249 -1;43343 -1;43406 -1;43456 -1;43477 -1;43506 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1609067) 67108864, degreeTerms% "11687 1;11688 -1;35184 -1;35429 -1;35447 -1;35630 -1;35993 -1;36364 -1;36380 -1;36665 -1;41514 -2;41769 -2;41807 -2;41888 -2;42414 -2;42709 -2;42751 -2;42848 -2;43104 -1;43224 -1;43249 -1;43343 -1;43406 -1;43456 -1;43477 -1;43506 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11688 B13632.33;35184 B13632.59;35429 B13632.17;35447 B13632.60;35630 B13632.18;35993 B13632.42;36364 B13632.74;36380 B13632.66;36665 B13632.20;41514 B13632.55;41769 B13632.21;41807 B13632.56;41888 B13632.77;42414 B13632.44;42709 B13632.23;42751 B13632.45;42848 B13632.78;41514 B13632.61;41769 B13632.25;41807 B13632.62;41888 B13632.75;42414 B13632.46;42709 B13632.27;42751 B13632.47;42848 B13632.76;43104 B13632.57;43224 B13632.29;43249 B13632.58;43343 B13632.30;43406 B13632.48;43456 B13632.31;43477 B13632.49;43506 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-199873) 8388608, degreeTerms% "11693 1;11699 -1;19863 -1;20793 -1;21363 -1;21511 -1;29586 -1;30276 -1;34316 -1;34657 -1;29607 -1;30287 -1;34337 -1;34667 -1;37765 -1;37839 -1;40790 -1;40883 -1;35415 -1;35623 -1;36356 -1;36658 -1;41768 -1;41888 -1;42708 -1;42848 -1;41779 -1;41894 -1;42720 -1;42855 -1;43225 -1;43344 -1;43457 -1;43507 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11699 B13632.33;19863 B13632.1;20793 B13632.2;21363 B13632.3;21511 B13632.4;29586 B13632.5;30276 B13632.71;34316 B13632.7;34657 B13632.8;29607 B13632.9;30287 B13632.72;34337 B13632.11;34667 B13632.12;37765 B13632.13;37839 B13632.73;40790 B13632.15;40883 B13632.16;35415 B13632.17;35623 B13632.18;36356 B13632.19;36658 B13632.20;41768 B13632.21;41888 B13632.22;42708 B13632.23;42848 B13632.24;41779 B13632.25;41894 B13632.26;42720 B13632.27;42855 B13632.28;43225 B13632.29;43344 B13632.30;43457 B13632.31;43507 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1399353) 67108864, degreeTerms% "11693 1;11698 -1;19888 -1;20793 -1;21380 -1;21511 -1;29635 -1;30276 -1;34365 -1;34657 -1;29646 -1;30287 -1;34371 -1;34667 -1;37798 -1;37839 -1;40815 -1;40883 -1;35443 -1;35623 -1;36375 -1;36658 -1;41806 -1;41888 -1;42750 -1;42848 -1;41813 -1;41894 -1;42758 -1;42855 -1;43250 -1;43344 -1;43478 -1;43507 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11698 B13632.33;19888 B13632.63;20793 B13632.2;21380 B13632.64;21511 B13632.4;29635 B13632.52;30276 B13632.71;34365 B13632.37;34657 B13632.8;29646 B13632.65;30287 B13632.72;34371 B13632.39;34667 B13632.12;37798 B13632.54;37839 B13632.73;40815 B13632.41;40883 B13632.16;35443 B13632.60;35623 B13632.18;36375 B13632.66;36658 B13632.20;41806 B13632.56;41888 B13632.22;42750 B13632.45;42848 B13632.24;41813 B13632.62;41894 B13632.26;42758 B13632.47;42855 B13632.28;43250 B13632.58;43344 B13632.30;43478 B13632.49;43507 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-623849) 33554432, degreeTerms% "11693 1;11697 -1;21020 -1;21363 -1;21380 -1;21511 -1;33900 -1;34316 -1;34365 -1;34657 -1;33909 -1;34337 -1;34371 -1;34667 -1;40602 -1;40790 -1;40815 -1;40883 -1;35988 -1;36356 -1;36375 -1;36658 -1;42413 -1;42708 -1;42750 -1;42848 -1;42424 -1;42720 -1;42758 -1;42855 -1;43407 -1;43457 -1;43478 -1;43507 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11697 B13632.33;21020 B13632.34;21363 B13632.3;21380 B13632.64;21511 B13632.4;33900 B13632.36;34316 B13632.7;34365 B13632.37;34657 B13632.8;33909 B13632.38;34337 B13632.11;34371 B13632.39;34667 B13632.12;40602 B13632.40;40790 B13632.15;40815 B13632.41;40883 B13632.16;35988 B13632.42;36356 B13632.19;36375 B13632.66;36658 B13632.20;42413 B13632.44;42708 B13632.23;42750 B13632.45;42848 B13632.24;42424 B13632.46;42720 B13632.27;42758 B13632.47;42855 B13632.28;43407 B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-921387) 33554432, degreeTerms% "11693 1;11696 -1;28968 -1;29586 -1;29635 -1;30276 -1;33900 -1;34316 -1;34365 -1;34657 -1;37520 -1;37765 -1;37798 -1;37839 -1;40602 -1;40790 -1;40815 -1;40883 -1;41513 -1;41768 -1;41806 -1;41888 -1;42413 -1;42708 -1;42750 -1;42848 -1;43105 -1;43225 -1;43250 -1;43344 -1;43407 -1;43457 -1;43478 -1;43507 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11696 B13632.33;28968 B13632.51;29586 B13632.5;29635 B13632.52;30276 B13632.71;33900 B13632.36;34316 B13632.7;34365 B13632.37;34657 B13632.8;37520 B13632.53;37765 B13632.13;37798 B13632.54;37839 B13632.73;40602 B13632.40;40790 B13632.15;40815 B13632.41;40883 B13632.16;41513 B13632.55;41768 B13632.21;41806 B13632.56;41888 B13632.22;42413 B13632.44;42708 B13632.23;42750 B13632.45;42848 B13632.24;43105 B13632.57;43225 B13632.29;43250 B13632.58;43344 B13632.30;43407 B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-885479) 33554432, degreeTerms% "11693 1;11695 -1;28986 -1;29607 -1;29646 -1;30287 -1;33909 -1;34337 -1;34371 -1;34667 -1;37520 -1;37765 -1;37798 -1;37839 -1;40602 -1;40790 -1;40815 -1;40883 -1;41523 -1;41779 -1;41813 -1;41894 -1;42424 -1;42720 -1;42758 -1;42855 -1;43105 -1;43225 -1;43250 -1;43344 -1;43407 -1;43457 -1;43478 -1;43507 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11695 B13632.33;28986 B13632.69;29607 B13632.9;29646 B13632.65;30287 B13632.72;33909 B13632.38;34337 B13632.11;34371 B13632.39;34667 B13632.12;37520 B13632.53;37765 B13632.13;37798 B13632.54;37839 B13632.73;40602 B13632.40;40790 B13632.15;40815 B13632.41;40883 B13632.16;41523 B13632.61;41779 B13632.25;41813 B13632.62;41894 B13632.26;42424 B13632.46;42720 B13632.27;42758 B13632.47;42855 B13632.28;43105 B13632.57;43225 B13632.29;43250 B13632.58;43344 B13632.30;43407 B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-644927) 33554432, degreeTerms% "11693 1;11694 -1;35178 -1;35415 -1;35443 -1;35623 -1;35988 -1;36356 -1;36375 -1;36658 -1;41513 -1;41768 -1;41806 -1;41888 -1;42413 -1;42708 -1;42750 -1;42848 -1;41523 -1;41779 -1;41813 -1;41894 -1;42424 -1;42720 -1;42758 -1;42855 -1;43105 -1;43225 -1;43250 -1;43344 -1;43407 -1;43457 -1;43478 -1;43507 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11694 B13632.33;35178 B13632.59;35415 B13632.17;35443 B13632.60;35623 B13632.18;35988 B13632.42;36356 B13632.19;36375 B13632.66;36658 B13632.20;41513 B13632.55;41768 B13632.21;41806 B13632.56;41888 B13632.22;42413 B13632.44;42708 B13632.23;42750 B13632.45;42848 B13632.24;41523 B13632.61;41779 B13632.25;41813 B13632.62;41894 B13632.26;42424 B13632.46;42720 B13632.27;42758 B13632.47;42855 B13632.28;43105 B13632.57;43225 B13632.29;43250 B13632.58;43344 B13632.30;43407 B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2677) 67108864, degreeTerms% "11700 1;11705 -1;19866 -1;20794 -1;21365 -1;21512 -1;29587 -1;30277 -1;34318 -1;34658 -1;29610 -1;30288 -1;34340 -1;34668 -1;37766 -1;37840 -1;40792 -1;40884 -1;35432 -1;35631 -1;36367 -1;36666 -1;41771 -1;41889 -1;42711 -1;42849 -1;41792 -1;41895 -1;42734 -1;42856 -1;43227 -1;43345 -1;43459 -1;43508 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11705 B13632.0;19866 B13632.1;20794 B13632.2;21365 B13632.70;21512 B13632.4;29587 B13632.5;30277 B13632.71;34318 B13632.7;34658 B13632.8;29610 B13632.9;30288 B13632.72;34340 B13632.11;34668 B13632.12;37766 B13632.13;37840 B13632.73;40792 B13632.15;40884 B13632.16;35432 B13632.17;35631 B13632.18;36367 B13632.74;36666 B13632.20;41771 B13632.21;41889 B13632.22;42711 B13632.23;42849 B13632.24;41792 B13632.25;41895 B13632.75;42734 B13632.27;42856 B13632.76;43227 B13632.29;43345 B13632.30;43459 B13632.31;43508 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (2677) 67108864, degreeTerms% "11700 1;11705 -1;19866 -1;20794 -1;21365 -1;21512 -1;29587 -1;30277 -1;34318 -1;34658 -1;29610 -1;30288 -1;34340 -1;34668 -1;37766 -1;37840 -1;40792 -1;40884 -1;35432 -1;35631 -1;36367 -1;36666 -1;41771 -1;41889 -1;42711 -1;42849 -1;41792 -1;41895 -1;42734 -1;42856 -1;43227 -1;43345 -1;43459 -1;43508 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-16719) 8388608, degreeTerms% "11700 1;11704 -1;21021 -1;21365 -2;21512 -1;33901 -1;34318 -2;34658 -1;33910 -1;34340 -2;34668 -1;40603 -1;40792 -2;40884 -1;35994 -1;36367 -2;36666 -1;42415 -1;42711 -2;42849 -1;42433 -1;42734 -2;42856 -1;43408 -1;43459 -2;43508 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11704 B13632.33;21021 B13632.34;21365 B13632.70;21365 B13632.64;21512 B13632.4;33901 B13632.36;34318 B13632.7;34318 B13632.37;34658 B13632.8;33910 B13632.38;34340 B13632.11;34340 B13632.39;34668 B13632.12;40603 B13632.40;40792 B13632.15;40792 B13632.41;40884 B13632.16;35994 B13632.42;36367 B13632.74;36367 B13632.66;36666 B13632.20;42415 B13632.44;42711 B13632.23;42711 B13632.45;42849 B13632.24;42433 B13632.46;42734 B13632.27;42734 B13632.47;42856 B13632.76;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-473903) 67108864, degreeTerms% "11700 1;11703 -1;28969 -1;29587 -2;30277 -1;33901 -1;34318 -2;34658 -1;37521 -1;37766 -2;37840 -1;40603 -1;40792 -2;40884 -1;41515 -1;41771 -2;41889 -1;42415 -1;42711 -2;42849 -1;43106 -1;43227 -2;43345 -1;43408 -1;43459 -2;43508 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11703 B13632.33;28969 B13632.51;29587 B13632.5;29587 B13632.52;30277 B13632.71;33901 B13632.36;34318 B13632.7;34318 B13632.37;34658 B13632.8;37521 B13632.53;37766 B13632.13;37766 B13632.54;37840 B13632.73;40603 B13632.40;40792 B13632.15;40792 B13632.41;40884 B13632.16;41515 B13632.55;41771 B13632.21;41771 B13632.56;41889 B13632.22;42415 B13632.44;42711 B13632.23;42711 B13632.45;42849 B13632.24;43106 B13632.57;43227 B13632.29;43227 B13632.58;43345 B13632.30;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (174437) 33554432, degreeTerms% "11700 1;11702 -1;28987 -1;29610 -2;30288 -1;33910 -1;34340 -2;34668 -1;37521 -1;37766 -2;37840 -1;40603 -1;40792 -2;40884 -1;41531 -1;41792 -2;41895 -1;42433 -1;42734 -2;42856 -1;43106 -1;43227 -2;43345 -1;43408 -1;43459 -2;43508 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11702 B13632.33;28987 B13632.69;29610 B13632.9;29610 B13632.65;30288 B13632.72;33910 B13632.38;34340 B13632.11;34340 B13632.39;34668 B13632.12;37521 B13632.53;37766 B13632.13;37766 B13632.54;37840 B13632.73;40603 B13632.40;40792 B13632.15;40792 B13632.41;40884 B13632.16;41531 B13632.61;41792 B13632.25;41792 B13632.62;41895 B13632.75;42433 B13632.46;42734 B13632.27;42734 B13632.47;42856 B13632.76;43106 B13632.57;43227 B13632.29;43227 B13632.58;43345 B13632.30;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-576277) 67108864, degreeTerms% "11700 1;11701 -1;35185 -1;35432 -2;35631 -1;35994 -1;36367 -2;36666 -1;41515 -1;41771 -2;41889 -1;42415 -1;42711 -2;42849 -1;41531 -1;41792 -2;41895 -1;42433 -1;42734 -2;42856 -1;43106 -1;43227 -2;43345 -1;43408 -1;43459 -2;43508 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11701 B13632.33;35185 B13632.59;35432 B13632.17;35432 B13632.60;35631 B13632.18;35994 B13632.42;36367 B13632.74;36367 B13632.66;36666 B13632.20;41515 B13632.55;41771 B13632.21;41771 B13632.56;41889 B13632.22;42415 B13632.44;42711 B13632.23;42711 B13632.45;42849 B13632.24;41531 B13632.61;41792 B13632.25;41792 B13632.62;41895 B13632.75;42433 B13632.46;42734 B13632.27;42734 B13632.47;42856 B13632.76;43106 B13632.57;43227 B13632.29;43227 B13632.58;43345 B13632.30;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (155535) 67108864, degreeTerms% "11706 1;11710 -1;19867 -1;20795 -1;21366 -1;21513 -1;29589 -1;30279 -2;34319 -1;34660 -2;29608 -1;34339 -1;37767 -1;37841 -1;40793 -1;40885 -1;35433 -1;35632 -1;36368 -1;36667 -1;41773 -1;41890 -2;42713 -1;42850 -2;41790 -1;42732 -1;43228 -1;43346 -1;43460 -1;43509 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11710 B13632.79;19867 B13632.1;20795 B13632.2;21366 B13632.70;21513 B13632.4;29589 B13632.5;30279 B13632.71;34319 B13632.7;34660 B13632.8;29608 B13632.9;30279 B13632.80;34339 B13632.11;34660 B13632.81;37767 B13632.13;37841 B13632.73;40793 B13632.15;40885 B13632.16;35433 B13632.17;35632 B13632.18;36368 B13632.74;36667 B13632.20;41773 B13632.21;41890 B13632.77;42713 B13632.23;42850 B13632.78;41790 B13632.25;41890 B13632.82;42732 B13632.27;42850 B13632.83;43228 B13632.29;43346 B13632.30;43460 B13632.31;43509 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (155535) 67108864, degreeTerms% "11706 1;11710 -1;19867 -1;20795 -1;21366 -1;21513 -1;29608 -1;30279 -2;34339 -1;34660 -2;29589 -1;34319 -1;37767 -1;37841 -1;40793 -1;40885 -1;35433 -1;35632 -1;36368 -1;36667 -1;41790 -1;41890 -2;42732 -1;42850 -2;41773 -1;42713 -1;43228 -1;43346 -1;43460 -1;43509 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11710 B13632.79;19867 B13632.1;20795 B13632.2;21366 B13632.70;21513 B13632.4;29589 B13632.5;30279 B13632.71;34319 B13632.7;34660 B13632.8;29608 B13632.9;30279 B13632.80;34339 B13632.11;34660 B13632.81;37767 B13632.13;37841 B13632.73;40793 B13632.15;40885 B13632.16;35433 B13632.17;35632 B13632.18;36368 B13632.74;36667 B13632.20;41773 B13632.21;41890 B13632.77;42713 B13632.23;42850 B13632.78;41790 B13632.25;41890 B13632.82;42732 B13632.27;42850 B13632.83;43228 B13632.29;43346 B13632.30;43460 B13632.31;43509 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4735) 524288, degreeTerms% "11706 1;11709 -1;21022 -1;21366 -2;21513 -1;33902 -2;34319 -2;34339 -2;34660 -2;40604 -1;40793 -2;40885 -1;35995 -1;36368 -2;36667 -1;42417 -2;42713 -2;42732 -2;42850 -2;43409 -1;43460 -2;43509 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11709 B13632.33;21022 B13632.34;21366 B13632.70;21366 B13632.84;21513 B13632.4;33902 B13632.36;34319 B13632.7;34339 B13632.37;34660 B13632.8;33902 B13632.85;34339 B13632.11;34319 B13632.39;34660 B13632.81;40604 B13632.40;40793 B13632.15;40793 B13632.86;40885 B13632.16;35995 B13632.42;36368 B13632.74;36368 B13632.87;36667 B13632.20;42417 B13632.44;42713 B13632.23;42732 B13632.45;42850 B13632.78;42417 B13632.88;42732 B13632.27;42713 B13632.47;42850 B13632.83;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-384981) 33554432, degreeTerms% "11706 1;11708 -1;28971 -1;29589 -1;29608 -1;30279 -1;33902 -1;34319 -1;34339 -1;34660 -1;37522 -1;37767 -2;37841 -1;40604 -1;40793 -2;40885 -1;41517 -1;41773 -1;41790 -1;41890 -1;42417 -1;42713 -1;42732 -1;42850 -1;43107 -1;43228 -2;43346 -1;43409 -1;43460 -2;43509 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11708 B13632.79;28971 B13632.51;29589 B13632.5;29608 B13632.52;30279 B13632.71;33902 B13632.36;34319 B13632.7;34339 B13632.37;34660 B13632.8;37522 B13632.53;37767 B13632.13;37767 B13632.90;37841 B13632.73;40604 B13632.40;40793 B13632.15;40793 B13632.86;40885 B13632.16;41517 B13632.55;41773 B13632.21;41790 B13632.56;41890 B13632.77;42417 B13632.44;42713 B13632.23;42732 B13632.45;42850 B13632.78;43107 B13632.57;43228 B13632.29;43228 B13632.91;43346 B13632.30;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-384981) 33554432, degreeTerms% "11706 1;11708 -1;28971 -1;29608 -1;29589 -1;30279 -1;33902 -1;34339 -1;34319 -1;34660 -1;37522 -1;37767 -2;37841 -1;40604 -1;40793 -2;40885 -1;41517 -1;41790 -1;41773 -1;41890 -1;42417 -1;42732 -1;42713 -1;42850 -1;43107 -1;43228 -2;43346 -1;43409 -1;43460 -2;43509 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11708 B13632.79;28971 B13632.51;29589 B13632.5;29608 B13632.52;30279 B13632.71;33902 B13632.36;34319 B13632.7;34339 B13632.37;34660 B13632.8;37522 B13632.53;37767 B13632.13;37767 B13632.90;37841 B13632.73;40604 B13632.40;40793 B13632.15;40793 B13632.86;40885 B13632.16;41517 B13632.55;41773 B13632.21;41790 B13632.56;41890 B13632.77;42417 B13632.44;42713 B13632.23;42732 B13632.45;42850 B13632.78;43107 B13632.57;43228 B13632.29;43228 B13632.91;43346 B13632.30;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-44501) 2097152, degreeTerms% "11706 1;11707 -1;35186 -1;35433 -2;35632 -1;35995 -1;36368 -2;36667 -1;41517 -2;41773 -2;41790 -2;41890 -2;42417 -2;42713 -2;42732 -2;42850 -2;43107 -1;43228 -2;43346 -1;43409 -1;43460 -2;43509 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11707 B13632.33;35186 B13632.59;35433 B13632.17;35433 B13632.92;35632 B13632.18;35995 B13632.42;36368 B13632.74;36368 B13632.87;36667 B13632.20;41517 B13632.55;41773 B13632.21;41790 B13632.56;41890 B13632.77;42417 B13632.44;42713 B13632.23;42732 B13632.45;42850 B13632.78;41517 B13632.93;41790 B13632.25;41773 B13632.62;41890 B13632.82;42417 B13632.88;42732 B13632.27;42713 B13632.47;42850 B13632.83;43107 B13632.57;43228 B13632.29;43228 B13632.91;43346 B13632.30;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-345045) 16777216, degreeTerms% "11711 1;11717 -1;19868 -1;20796 -1;21367 -1;21514 -1;29590 -1;30281 -1;34320 -1;34661 -1;29611 -1;30290 -1;34341 -1;34669 -1;37769 -1;37843 -1;40794 -1;40886 -1;35431 -1;35626 -1;36366 -1;36660 -1;41772 -1;41890 -1;42712 -1;42850 -1;41791 -1;41896 -1;42733 -1;42857 -1;43229 -1;43347 -1;43461 -1;43510 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11717 B13632.33;19868 B13632.1;20796 B13632.2;21367 B13632.70;21514 B13632.4;29590 B13632.5;30281 B13632.71;34320 B13632.7;34661 B13632.8;29611 B13632.9;30290 B13632.72;34341 B13632.11;34669 B13632.12;37769 B13632.13;37843 B13632.73;40794 B13632.15;40886 B13632.16;35431 B13632.17;35626 B13632.94;36366 B13632.74;36660 B13632.95;41772 B13632.21;41890 B13632.22;42712 B13632.23;42850 B13632.24;41791 B13632.25;41896 B13632.75;42733 B13632.27;42857 B13632.76;43229 B13632.29;43347 B13632.30;43461 B13632.31;43510 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-982441) 33554432, degreeTerms% "11711 1;11716 -1;19874 -1;20796 -1;21373 -1;21514 -1;29625 -1;30281 -1;34348 -1;34661 -1;29627 -1;30290 -1;34349 -1;34669 -1;37790 -1;37843 -1;40802 -1;40886 -1;35418 -1;35626 -1;36361 -1;36660 -1;41781 -1;41890 -1;42722 -1;42850 -1;41783 -1;41896 -1;42724 -1;42857 -1;43237 -1;43347 -1;43466 -1;43510 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11716 B13632.33;19874 B13632.63;20796 B13632.2;21373 B13632.35;21514 B13632.4;29625 B13632.52;30281 B13632.71;34348 B13632.37;34661 B13632.8;29627 B13632.65;30290 B13632.72;34349 B13632.39;34669 B13632.12;37790 B13632.54;37843 B13632.73;40802 B13632.41;40886 B13632.16;35418 B13632.60;35626 B13632.94;36361 B13632.43;36660 B13632.95;41781 B13632.56;41890 B13632.22;42722 B13632.45;42850 B13632.24;41783 B13632.62;41896 B13632.75;42724 B13632.47;42857 B13632.76;43237 B13632.58;43347 B13632.30;43466 B13632.49;43510 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-470575) 16777216, degreeTerms% "11711 1;11715 -1;21023 -1;21367 -1;21373 -1;21514 -1;33903 -1;34320 -1;34348 -1;34661 -1;33911 -1;34341 -1;34349 -1;34669 -1;40605 -1;40794 -1;40802 -1;40886 -1;35990 -1;36366 -1;36361 -1;36660 -1;42416 -1;42712 -1;42722 -1;42850 -1;42426 -1;42733 -1;42724 -1;42857 -1;43410 -1;43461 -1;43466 -1;43510 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11715 B13632.33;21023 B13632.34;21367 B13632.70;21373 B13632.35;21514 B13632.4;33903 B13632.36;34320 B13632.7;34348 B13632.37;34661 B13632.8;33911 B13632.38;34341 B13632.11;34349 B13632.39;34669 B13632.12;40605 B13632.40;40794 B13632.15;40802 B13632.41;40886 B13632.16;35990 B13632.96;36366 B13632.74;36361 B13632.43;36660 B13632.95;42416 B13632.44;42712 B13632.23;42722 B13632.45;42850 B13632.24;42426 B13632.88;42733 B13632.27;42724 B13632.47;42857 B13632.76;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1381747) 67108864, degreeTerms% "11711 1;11714 -1;28972 -1;29590 -1;29625 -1;30281 -1;33903 -1;34320 -1;34348 -1;34661 -1;37524 -1;37769 -1;37790 -1;37843 -1;40605 -1;40794 -1;40802 -1;40886 -1;41516 -1;41772 -1;41781 -1;41890 -1;42416 -1;42712 -1;42722 -1;42850 -1;43108 -1;43229 -1;43237 -1;43347 -1;43410 -1;43461 -1;43466 -1;43510 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11714 B13632.33;28972 B13632.51;29590 B13632.5;29625 B13632.52;30281 B13632.71;33903 B13632.36;34320 B13632.7;34348 B13632.37;34661 B13632.8;37524 B13632.53;37769 B13632.13;37790 B13632.54;37843 B13632.73;40605 B13632.40;40794 B13632.15;40802 B13632.41;40886 B13632.16;41516 B13632.55;41772 B13632.21;41781 B13632.56;41890 B13632.22;42416 B13632.44;42712 B13632.23;42722 B13632.45;42850 B13632.24;43108 B13632.57;43229 B13632.29;43237 B13632.58;43347 B13632.30;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-639825) 33554432, degreeTerms% "11711 1;11713 -1;28988 -1;29611 -1;29627 -1;30290 -1;33911 -1;34341 -1;34349 -1;34669 -1;37524 -1;37769 -1;37790 -1;37843 -1;40605 -1;40794 -1;40802 -1;40886 -1;41525 -1;41791 -1;41783 -1;41896 -1;42426 -1;42733 -1;42724 -1;42857 -1;43108 -1;43229 -1;43237 -1;43347 -1;43410 -1;43461 -1;43466 -1;43510 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11713 B13632.33;28988 B13632.69;29611 B13632.9;29627 B13632.65;30290 B13632.72;33911 B13632.38;34341 B13632.11;34349 B13632.39;34669 B13632.12;37524 B13632.53;37769 B13632.13;37790 B13632.54;37843 B13632.73;40605 B13632.40;40794 B13632.15;40802 B13632.41;40886 B13632.16;41525 B13632.93;41791 B13632.25;41783 B13632.62;41896 B13632.75;42426 B13632.88;42733 B13632.27;42724 B13632.47;42857 B13632.76;43108 B13632.57;43229 B13632.29;43237 B13632.58;43347 B13632.30;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1233287) 67108864, degreeTerms% "11711 1;11712 -1;35180 -1;35431 -1;35418 -1;35626 -1;35990 -1;36366 -1;36361 -1;36660 -1;41516 -1;41772 -1;41781 -1;41890 -1;42416 -1;42712 -1;42722 -1;42850 -1;41525 -1;41791 -1;41783 -1;41896 -1;42426 -1;42733 -1;42724 -1;42857 -1;43108 -1;43229 -1;43237 -1;43347 -1;43410 -1;43461 -1;43466 -1;43510 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11712 B13632.33;35180 B13632.97;35431 B13632.17;35418 B13632.60;35626 B13632.94;35990 B13632.96;36366 B13632.74;36361 B13632.43;36660 B13632.95;41516 B13632.55;41772 B13632.21;41781 B13632.56;41890 B13632.22;42416 B13632.44;42712 B13632.23;42722 B13632.45;42850 B13632.24;41525 B13632.93;41791 B13632.25;41783 B13632.62;41896 B13632.75;42426 B13632.88;42733 B13632.27;42724 B13632.47;42857 B13632.76;43108 B13632.57;43229 B13632.29;43237 B13632.58;43347 B13632.30;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2068909) 67108864, degreeTerms% "11718 1;11724 -1;19869 -1;20797 -1;21365 -1;21515 -1;29591 -1;30282 -1;34321 -1;34662 -1;29614 -1;30293 -1;34344 -1;34671 -1;37770 -1;37844 -1;40796 -1;40888 -1;35434 -1;35633 -1;36367 -1;36669 -1;41774 -1;41891 -1;42715 -1;42852 -1;41794 -1;41900 -1;42737 -1;42862 -1;43233 -1;43351 -1;43462 -1;43511 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11724 B13632.33;19869 B13632.1;20797 B13632.2;21365 B13632.3;21515 B13632.4;29591 B13632.5;30282 B13632.71;34321 B13632.7;34662 B13632.8;29614 B13632.9;30293 B13632.72;34344 B13632.11;34671 B13632.12;37770 B13632.13;37844 B13632.73;40796 B13632.15;40888 B13632.16;35434 B13632.17;35633 B13632.18;36367 B13632.19;36669 B13632.20;41774 B13632.21;41891 B13632.22;42715 B13632.23;42852 B13632.24;41794 B13632.25;41900 B13632.75;42737 B13632.27;42862 B13632.76;43233 B13632.29;43351 B13632.30;43462 B13632.31;43511 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1695877) 67108864, degreeTerms% "11718 1;11723 -1;19889 -1;20797 -1;21381 -1;21515 -1;29636 -1;30282 -1;34366 -1;34662 -1;29649 -1;30293 -1;34374 -1;34671 -1;37799 -1;37844 -1;40817 -1;40888 -1;35448 -1;35633 -1;36381 -1;36669 -1;41808 -1;41891 -1;42753 -1;42852 -1;41820 -1;41900 -1;42767 -1;42862 -1;43254 -1;43351 -1;43482 -1;43511 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11723 B13632.33;19889 B13632.63;20797 B13632.2;21381 B13632.64;21515 B13632.4;29636 B13632.52;30282 B13632.71;34366 B13632.37;34662 B13632.8;29649 B13632.65;30293 B13632.72;34374 B13632.39;34671 B13632.12;37799 B13632.54;37844 B13632.73;40817 B13632.41;40888 B13632.16;35448 B13632.60;35633 B13632.18;36381 B13632.66;36669 B13632.20;41808 B13632.56;41891 B13632.22;42753 B13632.45;42852 B13632.24;41820 B13632.62;41900 B13632.75;42767 B13632.47;42862 B13632.76;43254 B13632.58;43351 B13632.30;43482 B13632.49;43511 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-700267) 33554432, degreeTerms% "11718 1;11722 -1;21008 -1;21365 -1;21381 -1;21515 -1;33904 -1;34321 -1;34366 -1;34662 -1;33914 -1;34344 -1;34374 -1;34671 -1;40607 -1;40796 -1;40817 -1;40888 -1;35980 -1;36367 -1;36381 -1;36669 -1;42419 -1;42715 -1;42753 -1;42852 -1;42436 -1;42737 -1;42767 -1;42862 -1;43415 -1;43462 -1;43482 -1;43511 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11722 B13632.33;21008 B13632.34;21365 B13632.3;21381 B13632.64;21515 B13632.4;33904 B13632.36;34321 B13632.7;34366 B13632.37;34662 B13632.8;33914 B13632.38;34344 B13632.11;34374 B13632.39;34671 B13632.12;40607 B13632.40;40796 B13632.15;40817 B13632.41;40888 B13632.16;35980 B13632.42;36367 B13632.19;36381 B13632.66;36669 B13632.20;42419 B13632.44;42715 B13632.23;42753 B13632.45;42852 B13632.24;42436 B13632.46;42737 B13632.27;42767 B13632.47;42862 B13632.76;43415 B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-89915) 4194304, degreeTerms% "11718 1;11721 -1;28973 -1;29591 -1;29636 -1;30282 -1;33904 -1;34321 -1;34366 -1;34662 -1;37525 -1;37770 -1;37799 -1;37844 -1;40607 -1;40796 -1;40817 -1;40888 -1;41518 -1;41774 -1;41808 -1;41891 -1;42419 -1;42715 -1;42753 -1;42852 -1;43112 -1;43233 -1;43254 -1;43351 -1;43415 -1;43462 -1;43482 -1;43511 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11721 B13632.33;28973 B13632.51;29591 B13632.5;29636 B13632.52;30282 B13632.71;33904 B13632.36;34321 B13632.7;34366 B13632.37;34662 B13632.8;37525 B13632.53;37770 B13632.13;37799 B13632.54;37844 B13632.73;40607 B13632.40;40796 B13632.15;40817 B13632.41;40888 B13632.16;41518 B13632.55;41774 B13632.21;41808 B13632.56;41891 B13632.22;42419 B13632.44;42715 B13632.23;42753 B13632.45;42852 B13632.24;43112 B13632.57;43233 B13632.29;43254 B13632.58;43351 B13632.30;43415 B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-51227) 2097152, degreeTerms% "11718 1;11720 -1;28991 -1;29614 -1;29649 -1;30293 -1;33914 -1;34344 -1;34374 -1;34671 -1;37525 -1;37770 -1;37799 -1;37844 -1;40607 -1;40796 -1;40817 -1;40888 -1;41533 -1;41794 -1;41820 -1;41900 -1;42436 -1;42737 -1;42767 -1;42862 -1;43112 -1;43233 -1;43254 -1;43351 -1;43415 -1;43462 -1;43482 -1;43511 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11720 B13632.33;28991 B13632.69;29614 B13632.9;29649 B13632.65;30293 B13632.72;33914 B13632.38;34344 B13632.11;34374 B13632.39;34671 B13632.12;37525 B13632.53;37770 B13632.13;37799 B13632.54;37844 B13632.73;40607 B13632.40;40796 B13632.15;40817 B13632.41;40888 B13632.16;41533 B13632.61;41794 B13632.25;41820 B13632.62;41900 B13632.75;42436 B13632.46;42737 B13632.27;42767 B13632.47;42862 B13632.76;43112 B13632.57;43233 B13632.29;43254 B13632.58;43351 B13632.30;43415 B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows13680
end
