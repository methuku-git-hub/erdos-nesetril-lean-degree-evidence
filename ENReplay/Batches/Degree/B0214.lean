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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061
public import ENReplay.Keys.P051

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1316555) 67108864, degreeTerms% "11718 1;11719 -1;35187 -1;35434 -1;35448 -1;35633 -1;35980 -1;36367 -1;36381 -1;36669 -1;41518 -1;41774 -1;41808 -1;41891 -1;42419 -1;42715 -1;42753 -1;42852 -1;41533 -1;41794 -1;41820 -1;41900 -1;42436 -1;42737 -1;42767 -1;42862 -1;43112 -1;43233 -1;43254 -1;43351 -1;43415 -1;43462 -1;43482 -1;43511 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11719 B13632.33;35187 B13632.59;35434 B13632.17;35448 B13632.60;35633 B13632.18;35980 B13632.42;36367 B13632.19;36381 B13632.66;36669 B13632.20;41518 B13632.55;41774 B13632.21;41808 B13632.56;41891 B13632.22;42419 B13632.44;42715 B13632.23;42753 B13632.45;42852 B13632.24;41533 B13632.61;41794 B13632.25;41820 B13632.62;41900 B13632.75;42436 B13632.46;42737 B13632.27;42767 B13632.47;42862 B13632.76;43112 B13632.57;43233 B13632.29;43254 B13632.58;43351 B13632.30;43415 B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-33453) 8388608, degreeTerms% "11725 1;11731 -1;19870 -1;20798 -1;21366 -1;21516 -1;29593 -1;30284 -1;34323 -1;34664 -1;29612 -1;30291 -1;34342 -1;34670 -1;37772 -1;37845 -1;40797 -1;40889 -1;35435 -1;35634 -1;36368 -1;36670 -1;41775 -1;41892 -1;42716 -1;42853 -1;41793 -1;41899 -1;42736 -1;42861 -1;43234 -1;43352 -1;43463 -1;43512 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11731 B13632.33;19870 B13632.1;20798 B13632.2;21366 B13632.3;21516 B13632.4;29593 B13632.5;30284 B13632.71;34323 B13632.7;34664 B13632.8;29612 B13632.9;30291 B13632.72;34342 B13632.11;34670 B13632.12;37772 B13632.13;37845 B13632.73;40797 B13632.15;40889 B13632.16;35435 B13632.17;35634 B13632.18;36368 B13632.19;36670 B13632.20;41775 B13632.21;41892 B13632.22;42716 B13632.23;42853 B13632.24;41793 B13632.25;41899 B13632.75;42736 B13632.27;42861 B13632.76;43234 B13632.29;43352 B13632.30;43463 B13632.31;43512 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-583187) 67108864, degreeTerms% "11725 1;11730 -1;19890 -1;20798 -1;21382 -1;21516 -1;29638 -1;30284 -1;34368 -1;34664 -1;29647 -1;30291 -1;34372 -1;34670 -1;37801 -1;37845 -1;40818 -1;40889 -1;35449 -1;35634 -1;36382 -1;36670 -1;41809 -1;41892 -1;42754 -1;42853 -1;41819 -1;41899 -1;42766 -1;42861 -1;43255 -1;43352 -1;43483 -1;43512 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11730 B13632.33;19890 B13632.63;20798 B13632.2;21382 B13632.64;21516 B13632.4;29638 B13632.52;30284 B13632.71;34368 B13632.37;34664 B13632.8;29647 B13632.65;30291 B13632.72;34372 B13632.39;34670 B13632.12;37801 B13632.54;37845 B13632.73;40818 B13632.41;40889 B13632.16;35449 B13632.60;35634 B13632.18;36382 B13632.66;36670 B13632.20;41809 B13632.56;41892 B13632.22;42754 B13632.45;42853 B13632.24;41819 B13632.62;41899 B13632.75;42766 B13632.47;42861 B13632.76;43255 B13632.58;43352 B13632.30;43483 B13632.49;43512 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-120395) 16777216, degreeTerms% "11725 1;11729 -1;21009 -1;21366 -1;21382 -1;21516 -1;33906 -1;34323 -1;34368 -1;34664 -1;33912 -1;34342 -1;34372 -1;34670 -1;40608 -1;40797 -1;40818 -1;40889 -1;35981 -1;36368 -1;36382 -1;36670 -1;42420 -1;42716 -1;42754 -1;42853 -1;42435 -1;42736 -1;42766 -1;42861 -1;43416 -1;43463 -1;43483 -1;43512 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11729 B13632.33;21009 B13632.98;21366 B13632.3;21382 B13632.64;21516 B13632.4;33906 B13632.36;34323 B13632.7;34368 B13632.37;34664 B13632.8;33912 B13632.38;34342 B13632.11;34372 B13632.39;34670 B13632.12;40608 B13632.40;40797 B13632.15;40818 B13632.41;40889 B13632.16;35981 B13632.99;36368 B13632.19;36382 B13632.66;36670 B13632.20;42420 B13632.44;42716 B13632.23;42754 B13632.45;42853 B13632.24;42435 B13632.46;42736 B13632.27;42766 B13632.47;42861 B13632.76;43416 B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (24199) 16777216, degreeTerms% "11725 1;11728 -1;28975 -1;29593 -1;29638 -1;30284 -1;33906 -1;34323 -1;34368 -1;34664 -1;37527 -1;37772 -1;37801 -1;37845 -1;40608 -1;40797 -1;40818 -1;40889 -1;41519 -1;41775 -1;41809 -1;41892 -1;42420 -1;42716 -1;42754 -1;42853 -1;43113 -1;43234 -1;43255 -1;43352 -1;43416 -1;43463 -1;43483 -1;43512 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11728 B13632.33;28975 B13632.51;29593 B13632.5;29638 B13632.52;30284 B13632.71;33906 B13632.36;34323 B13632.7;34368 B13632.37;34664 B13632.8;37527 B13632.53;37772 B13632.13;37801 B13632.54;37845 B13632.73;40608 B13632.40;40797 B13632.15;40818 B13632.41;40889 B13632.16;41519 B13632.55;41775 B13632.21;41809 B13632.56;41892 B13632.22;42420 B13632.44;42716 B13632.23;42754 B13632.45;42853 B13632.24;43113 B13632.57;43234 B13632.29;43255 B13632.58;43352 B13632.30;43416 B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-79833) 8388608, degreeTerms% "11725 1;11727 -1;28989 -1;29612 -1;29647 -1;30291 -1;33912 -1;34342 -1;34372 -1;34670 -1;37527 -1;37772 -1;37801 -1;37845 -1;40608 -1;40797 -1;40818 -1;40889 -1;41532 -1;41793 -1;41819 -1;41899 -1;42435 -1;42736 -1;42766 -1;42861 -1;43113 -1;43234 -1;43255 -1;43352 -1;43416 -1;43463 -1;43483 -1;43512 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11727 B13632.33;28989 B13632.69;29612 B13632.9;29647 B13632.65;30291 B13632.72;33912 B13632.38;34342 B13632.11;34372 B13632.39;34670 B13632.12;37527 B13632.53;37772 B13632.13;37801 B13632.54;37845 B13632.73;40608 B13632.40;40797 B13632.15;40818 B13632.41;40889 B13632.16;41532 B13632.61;41793 B13632.25;41819 B13632.62;41899 B13632.75;42435 B13632.46;42736 B13632.27;42766 B13632.47;42861 B13632.76;43113 B13632.57;43234 B13632.29;43255 B13632.58;43352 B13632.30;43416 B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-16251) 16777216, degreeTerms% "11725 1;11726 -1;35188 -1;35435 -1;35449 -1;35634 -1;35981 -1;36368 -1;36382 -1;36670 -1;41519 -1;41775 -1;41809 -1;41892 -1;42420 -1;42716 -1;42754 -1;42853 -1;41532 -1;41793 -1;41819 -1;41899 -1;42435 -1;42736 -1;42766 -1;42861 -1;43113 -1;43234 -1;43255 -1;43352 -1;43416 -1;43463 -1;43483 -1;43512 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11726 B13632.33;35188 B13632.59;35435 B13632.17;35449 B13632.60;35634 B13632.18;35981 B13632.99;36368 B13632.19;36382 B13632.66;36670 B13632.20;41519 B13632.55;41775 B13632.21;41809 B13632.56;41892 B13632.22;42420 B13632.44;42716 B13632.23;42754 B13632.45;42853 B13632.24;41532 B13632.61;41793 B13632.25;41819 B13632.62;41899 B13632.75;42435 B13632.46;42736 B13632.27;42766 B13632.47;42861 B13632.76;43113 B13632.57;43234 B13632.29;43255 B13632.58;43352 B13632.30;43416 B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2015291) 67108864, degreeTerms% "11732 1;11737 -1;19871 -1;20799 -1;21368 -1;21517 -1;29624 -2;30294 -2;34346 -2;34673 -2;37789 -1;37846 -1;40800 -1;40890 -1;35413 -1;35621 -1;36354 -1;36657 -1;41778 -2;41893 -2;42719 -2;42854 -2;43235 -1;43353 -1;43464 -1;43513 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11737 B13632.33;19871 B13632.1;20799 B13632.2;21368 B13632.3;21517 B13632.4;29624 B13632.5;30294 B13632.6;34346 B13632.7;34673 B13632.8;29624 B13632.9;30294 B13632.10;34346 B13632.11;34673 B13632.12;37789 B13632.13;37846 B13632.73;40800 B13632.15;40890 B13632.16;35413 B13632.17;35621 B13632.18;36354 B13632.19;36657 B13632.20;41778 B13632.21;41893 B13632.22;42719 B13632.23;42854 B13632.24;41778 B13632.25;41893 B13632.26;42719 B13632.27;42854 B13632.28;43235 B13632.29;43353 B13632.30;43464 B13632.31;43513 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-590211) 16777216, degreeTerms% "11732 1;11736 -1;19891 -1;20799 -1;21384 -1;21517 -1;29650 -2;30294 -2;34376 -2;34673 -2;37807 -1;37846 -1;40821 -1;40890 -1;35442 -1;35621 -1;36374 -1;36657 -1;41812 -2;41893 -2;42757 -2;42854 -2;43256 -1;43353 -1;43484 -1;43513 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11736 B13632.33;19891 B13632.63;20799 B13632.2;21384 B13632.64;21517 B13632.4;29650 B13632.52;30294 B13632.6;34376 B13632.37;34673 B13632.8;29650 B13632.65;30294 B13632.10;34376 B13632.39;34673 B13632.12;37807 B13632.54;37846 B13632.73;40821 B13632.41;40890 B13632.16;35442 B13632.60;35621 B13632.18;36374 B13632.66;36657 B13632.20;41812 B13632.56;41893 B13632.22;42757 B13632.45;42854 B13632.24;41812 B13632.62;41893 B13632.26;42757 B13632.47;42854 B13632.28;43256 B13632.58;43353 B13632.30;43484 B13632.49;43513 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-947847) 33554432, degreeTerms% "11732 1;11735 -1;21024 -1;21368 -1;21384 -1;21517 -1;33916 -2;34346 -2;34376 -2;34673 -2;40611 -1;40800 -1;40821 -1;40890 -1;35987 -1;36354 -1;36374 -1;36657 -1;42423 -2;42719 -2;42757 -2;42854 -2;43417 -1;43464 -1;43484 -1;43513 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11735 B13632.33;21024 B13632.34;21368 B13632.3;21384 B13632.64;21517 B13632.4;33916 B13632.36;34346 B13632.7;34376 B13632.37;34673 B13632.8;33916 B13632.38;34346 B13632.11;34376 B13632.39;34673 B13632.12;40611 B13632.40;40800 B13632.15;40821 B13632.41;40890 B13632.16;35987 B13632.42;36354 B13632.19;36374 B13632.66;36657 B13632.20;42423 B13632.44;42719 B13632.23;42757 B13632.45;42854 B13632.24;42423 B13632.46;42719 B13632.27;42757 B13632.47;42854 B13632.28;43417 B13632.48;43464 B13632.31;43484 B13632.49;43513 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-371423) 16777216, degreeTerms% "11732 1;11734 -1;28992 -1;29624 -1;29650 -1;30294 -1;33916 -1;34346 -1;34376 -1;34673 -1;37535 -1;37789 -1;37807 -1;37846 -1;40611 -1;40800 -1;40821 -1;40890 -1;41522 -1;41778 -1;41812 -1;41893 -1;42423 -1;42719 -1;42757 -1;42854 -1;43114 -1;43235 -1;43256 -1;43353 -1;43417 -1;43464 -1;43484 -1;43513 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11734 B13632.50;28992 B13632.51;29624 B13632.5;29650 B13632.52;30294 B13632.6;33916 B13632.36;34346 B13632.7;34376 B13632.37;34673 B13632.8;37535 B13632.53;37789 B13632.13;37807 B13632.54;37846 B13632.73;40611 B13632.40;40800 B13632.15;40821 B13632.41;40890 B13632.16;41522 B13632.55;41778 B13632.21;41812 B13632.56;41893 B13632.22;42423 B13632.44;42719 B13632.23;42757 B13632.45;42854 B13632.24;43114 B13632.57;43235 B13632.29;43256 B13632.58;43353 B13632.30;43417 B13632.48;43464 B13632.31;43484 B13632.49;43513 B13632.32"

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-371423) 16777216, degreeTerms% "11732 1;11734 -1;28992 -1;29624 -1;29650 -1;30294 -1;33916 -1;34346 -1;34376 -1;34673 -1;37535 -1;37789 -1;37807 -1;37846 -1;40611 -1;40800 -1;40821 -1;40890 -1;41522 -1;41778 -1;41812 -1;41893 -1;42423 -1;42719 -1;42757 -1;42854 -1;43114 -1;43235 -1;43256 -1;43353 -1;43417 -1;43464 -1;43484 -1;43513 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1900011) 67108864, degreeTerms% "11732 1;11733 -1;35177 -1;35413 -1;35442 -1;35621 -1;35987 -1;36354 -1;36374 -1;36657 -1;41522 -2;41778 -2;41812 -2;41893 -2;42423 -2;42719 -2;42757 -2;42854 -2;43114 -1;43235 -1;43256 -1;43353 -1;43417 -1;43464 -1;43484 -1;43513 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11733 B13632.33;35177 B13632.59;35413 B13632.17;35442 B13632.60;35621 B13632.18;35987 B13632.42;36354 B13632.19;36374 B13632.66;36657 B13632.20;41522 B13632.55;41778 B13632.21;41812 B13632.56;41893 B13632.22;42423 B13632.44;42719 B13632.23;42757 B13632.45;42854 B13632.24;41522 B13632.61;41778 B13632.25;41812 B13632.62;41893 B13632.26;42423 B13632.46;42719 B13632.27;42757 B13632.47;42854 B13632.28;43114 B13632.57;43235 B13632.29;43256 B13632.58;43353 B13632.30;43417 B13632.48;43464 B13632.31;43484 B13632.49;43513 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-36261) 16777216, degreeTerms% "11738 1;11742 -1;19875 -1;20801 -1;21374 -1;21518 -1;29628 -2;30295 -2;34350 -2;34674 -2;37792 -1;37847 -1;40803 -1;40891 -1;35417 -1;35624 -1;36360 -1;36659 -1;41782 -2;41895 -2;42723 -2;42856 -2;43238 -1;43354 -1;43467 -1;43514 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11742 B13632.0;19875 B13632.1;20801 B13632.2;21374 B13632.3;21518 B13632.4;29628 B13632.5;30295 B13632.6;34350 B13632.7;34674 B13632.8;29628 B13632.9;30295 B13632.10;34350 B13632.11;34674 B13632.12;37792 B13632.13;37847 B13632.73;40803 B13632.15;40891 B13632.16;35417 B13632.17;35624 B13632.18;36360 B13632.19;36659 B13632.20;41782 B13632.21;41895 B13632.22;42723 B13632.23;42856 B13632.24;41782 B13632.25;41895 B13632.26;42723 B13632.27;42856 B13632.28;43238 B13632.29;43354 B13632.30;43467 B13632.31;43514 B13632.32"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-36261) 16777216, degreeTerms% "11738 1;11742 -1;19875 -1;20801 -1;21374 -1;21518 -1;29628 -2;30295 -2;34350 -2;34674 -2;37792 -1;37847 -1;40803 -1;40891 -1;35417 -1;35624 -1;36360 -1;36659 -1;41782 -2;41895 -2;42723 -2;42856 -2;43238 -1;43354 -1;43467 -1;43514 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-771603) 33554432, degreeTerms% "11738 1;11741 -1;21025 -1;21374 -2;21518 -1;33917 -2;34350 -4;34674 -2;40612 -1;40803 -2;40891 -1;35989 -1;36360 -2;36659 -1;42425 -2;42723 -4;42856 -2;43418 -1;43467 -2;43514 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11741 B13632.33;21025 B13632.34;21374 B13632.3;21374 B13632.35;21518 B13632.4;33917 B13632.36;34350 B13632.7;34350 B13632.37;34674 B13632.8;33917 B13632.38;34350 B13632.11;34350 B13632.39;34674 B13632.12;40612 B13632.40;40803 B13632.15;40803 B13632.41;40891 B13632.16;35989 B13632.42;36360 B13632.19;36360 B13632.43;36659 B13632.20;42425 B13632.44;42723 B13632.23;42723 B13632.45;42856 B13632.24;42425 B13632.46;42723 B13632.27;42723 B13632.47;42856 B13632.28;43418 B13632.48;43467 B13632.31;43467 B13632.49;43514 B13632.32"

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

end EN.Certificate.ReplayDegreeRows.Rows13696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-521901) 67108864, degreeTerms% "11738 1;11740 -1;28993 -1;29628 -2;30295 -1;33917 -1;34350 -2;34674 -1;37536 -1;37792 -2;37847 -1;40612 -1;40803 -2;40891 -1;41524 -1;41782 -2;41895 -1;42425 -1;42723 -2;42856 -1;43115 -1;43238 -2;43354 -1;43418 -1;43467 -2;43514 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11740 B13632.50;28993 B13632.51;29628 B13632.5;29628 B13632.52;30295 B13632.6;33917 B13632.36;34350 B13632.7;34350 B13632.37;34674 B13632.8;37536 B13632.53;37792 B13632.13;37792 B13632.54;37847 B13632.73;40612 B13632.40;40803 B13632.15;40803 B13632.41;40891 B13632.16;41524 B13632.55;41782 B13632.21;41782 B13632.56;41895 B13632.22;42425 B13632.44;42723 B13632.23;42723 B13632.45;42856 B13632.24;43115 B13632.57;43238 B13632.29;43238 B13632.58;43354 B13632.30;43418 B13632.48;43467 B13632.31;43467 B13632.49;43514 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-521901) 67108864, degreeTerms% "11738 1;11740 -1;28993 -1;29628 -2;30295 -1;33917 -1;34350 -2;34674 -1;37536 -1;37792 -2;37847 -1;40612 -1;40803 -2;40891 -1;41524 -1;41782 -2;41895 -1;42425 -1;42723 -2;42856 -1;43115 -1;43238 -2;43354 -1;43418 -1;43467 -2;43514 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-775711) 67108864, degreeTerms% "11738 1;11739 -1;35179 -1;35417 -2;35624 -1;35989 -1;36360 -2;36659 -1;41524 -2;41782 -4;41895 -2;42425 -2;42723 -4;42856 -2;43115 -1;43238 -2;43354 -1;43418 -1;43467 -2;43514 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11739 B13632.33;35179 B13632.59;35417 B13632.17;35417 B13632.60;35624 B13632.18;35989 B13632.42;36360 B13632.19;36360 B13632.43;36659 B13632.20;41524 B13632.55;41782 B13632.21;41782 B13632.56;41895 B13632.22;42425 B13632.44;42723 B13632.23;42723 B13632.45;42856 B13632.24;41524 B13632.61;41782 B13632.25;41782 B13632.62;41895 B13632.26;42425 B13632.46;42723 B13632.27;42723 B13632.47;42856 B13632.28;43115 B13632.57;43238 B13632.29;43238 B13632.58;43354 B13632.30;43418 B13632.48;43467 B13632.31;43467 B13632.49;43514 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-29647) 1048576, degreeTerms% "11743 1;11749 -1;19876 -1;20803 -1;21371 -1;21519 -1;29629 -1;30296 -1;34351 -1;34675 -1;29631 -1;30297 -1;34353 -1;34676 -1;37793 -1;37848 -1;40805 -1;40893 -1;35419 -1;35627 -1;36359 -1;36662 -1;41784 -1;41897 -1;42726 -1;42859 -1;41785 -1;41898 -1;42727 -1;42860 -1;43241 -1;43357 -1;43468 -1;43515 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11749 B13632.33;19876 B13632.1;20803 B13632.2;21371 B13632.3;21519 B13632.4;29629 B13632.5;30296 B13632.6;34351 B13632.7;34675 B13632.8;29631 B13632.9;30297 B13632.10;34353 B13632.11;34676 B13632.12;37793 B13632.13;37848 B13632.73;40805 B13632.15;40893 B13632.16;35419 B13632.17;35627 B13632.18;36359 B13632.19;36662 B13632.20;41784 B13632.21;41897 B13632.22;42726 B13632.23;42859 B13632.24;41785 B13632.25;41898 B13632.26;42727 B13632.27;42860 B13632.28;43241 B13632.29;43357 B13632.30;43468 B13632.31;43515 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-482427) 16777216, degreeTerms% "11743 1;11748 -1;19892 -1;20803 -1;21383 -1;21519 -1;29651 -1;30296 -1;34377 -1;34675 -1;29653 -1;30297 -1;34379 -1;34676 -1;37808 -1;37848 -1;40823 -1;40893 -1;35444 -1;35627 -1;36377 -1;36662 -1;41814 -1;41897 -1;42760 -1;42859 -1;41815 -1;41898 -1;42761 -1;42860 -1;43259 -1;43357 -1;43486 -1;43515 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11748 B13632.33;19892 B13632.63;20803 B13632.2;21383 B13632.35;21519 B13632.4;29651 B13632.52;30296 B13632.6;34377 B13632.37;34675 B13632.8;29653 B13632.65;30297 B13632.10;34379 B13632.39;34676 B13632.12;37808 B13632.54;37848 B13632.73;40823 B13632.41;40893 B13632.16;35444 B13632.60;35627 B13632.18;36377 B13632.66;36662 B13632.20;41814 B13632.56;41897 B13632.22;42760 B13632.45;42859 B13632.24;41815 B13632.62;41898 B13632.26;42761 B13632.47;42860 B13632.28;43259 B13632.58;43357 B13632.30;43486 B13632.49;43515 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1814307) 67108864, degreeTerms% "11743 1;11747 -1;21010 -1;21371 -1;21383 -1;21519 -1;33918 -1;34351 -1;34377 -1;34675 -1;33920 -1;34353 -1;34379 -1;34676 -1;40614 -1;40805 -1;40823 -1;40893 -1;35979 -1;36359 -1;36377 -1;36662 -1;42428 -1;42726 -1;42760 -1;42859 -1;42429 -1;42727 -1;42761 -1;42860 -1;43422 -1;43468 -1;43486 -1;43515 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11747 B13632.33;21010 B13632.34;21371 B13632.3;21383 B13632.35;21519 B13632.4;33918 B13632.36;34351 B13632.7;34377 B13632.37;34675 B13632.8;33920 B13632.38;34353 B13632.11;34379 B13632.39;34676 B13632.12;40614 B13632.40;40805 B13632.15;40823 B13632.41;40893 B13632.16;35979 B13632.42;36359 B13632.19;36377 B13632.66;36662 B13632.20;42428 B13632.44;42726 B13632.23;42760 B13632.45;42859 B13632.24;42429 B13632.46;42727 B13632.27;42761 B13632.47;42860 B13632.28;43422 B13632.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1468755) 67108864, degreeTerms% "11743 1;11746 -1;28994 -1;29629 -1;29651 -1;30296 -1;33918 -1;34351 -1;34377 -1;34675 -1;37537 -1;37793 -1;37808 -1;37848 -1;40614 -1;40805 -1;40823 -1;40893 -1;41526 -1;41784 -1;41814 -1;41897 -1;42428 -1;42726 -1;42760 -1;42859 -1;43118 -1;43241 -1;43259 -1;43357 -1;43422 -1;43468 -1;43486 -1;43515 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11746 B13632.33;28994 B13632.51;29629 B13632.5;29651 B13632.52;30296 B13632.6;33918 B13632.36;34351 B13632.7;34377 B13632.37;34675 B13632.8;37537 B13632.53;37793 B13632.13;37808 B13632.54;37848 B13632.73;40614 B13632.40;40805 B13632.15;40823 B13632.41;40893 B13632.16;41526 B13632.55;41784 B13632.21;41814 B13632.56;41897 B13632.22;42428 B13632.44;42726 B13632.23;42760 B13632.45;42859 B13632.24;43118 B13632.57;43241 B13632.29;43259 B13632.58;43357 B13632.30;43422 B13632.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1684873) 67108864, degreeTerms% "11743 1;11745 -1;28996 -1;29631 -1;29653 -1;30297 -1;33920 -1;34353 -1;34379 -1;34676 -1;37537 -1;37793 -1;37808 -1;37848 -1;40614 -1;40805 -1;40823 -1;40893 -1;41527 -1;41785 -1;41815 -1;41898 -1;42429 -1;42727 -1;42761 -1;42860 -1;43118 -1;43241 -1;43259 -1;43357 -1;43422 -1;43468 -1;43486 -1;43515 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11745 B13632.33;28996 B13632.69;29631 B13632.9;29653 B13632.65;30297 B13632.10;33920 B13632.38;34353 B13632.11;34379 B13632.39;34676 B13632.12;37537 B13632.53;37793 B13632.13;37808 B13632.54;37848 B13632.73;40614 B13632.40;40805 B13632.15;40823 B13632.41;40893 B13632.16;41527 B13632.61;41785 B13632.25;41815 B13632.62;41898 B13632.26;42429 B13632.46;42727 B13632.27;42761 B13632.47;42860 B13632.28;43118 B13632.57;43241 B13632.29;43259 B13632.58;43357 B13632.30;43422 B13632.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-209565) 8388608, degreeTerms% "11743 1;11744 -1;35181 -1;35419 -1;35444 -1;35627 -1;35979 -1;36359 -1;36377 -1;36662 -1;41526 -1;41784 -1;41814 -1;41897 -1;42428 -1;42726 -1;42760 -1;42859 -1;41527 -1;41785 -1;41815 -1;41898 -1;42429 -1;42727 -1;42761 -1;42860 -1;43118 -1;43241 -1;43259 -1;43357 -1;43422 -1;43468 -1;43486 -1;43515 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11744 B13632.33;35181 B13632.59;35419 B13632.17;35444 B13632.60;35627 B13632.18;35979 B13632.42;36359 B13632.19;36377 B13632.66;36662 B13632.20;41526 B13632.55;41784 B13632.21;41814 B13632.56;41897 B13632.22;42428 B13632.44;42726 B13632.23;42760 B13632.45;42859 B13632.24;41527 B13632.61;41785 B13632.25;41815 B13632.62;41898 B13632.26;42429 B13632.46;42727 B13632.27;42761 B13632.47;42860 B13632.28;43118 B13632.57;43241 B13632.29;43259 B13632.58;43357 B13632.30;43422 B13632.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (35247) 67108864, degreeTerms% "11750 1;11755 -1;19893 -1;20804 -1;21378 -1;21520 -1;29654 -1;30298 -1;34381 -1;34678 -1;29659 -1;30300 -1;34388 -1;34682 -1;37810 -1;37849 -1;40828 -1;40896 -1;35451 -1;35636 -1;36379 -1;36675 -1;41823 -1;41901 -1;42775 -1;42866 -1;41827 -1;41905 -1;42779 -1;42870 -1;43267 -1;43365 -1;43487 -1;43516 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11755 B13632.0;19893 B13632.1;20804 B13632.2;21378 B13632.3;21520 B13632.4;29654 B13632.5;30298 B13632.6;34381 B13632.7;34678 B13632.8;29659 B13632.9;30300 B13632.10;34388 B13632.11;34682 B13632.12;37810 B13632.13;37849 B13632.73;40828 B13632.15;40896 B13632.16;35451 B13632.17;35636 B13632.18;36379 B13632.19;36675 B13632.20;41823 B13632.21;41901 B13632.22;42775 B13632.23;42866 B13632.24;41827 B13632.25;41905 B13632.26;42779 B13632.27;42870 B13632.28;43267 B13632.29;43365 B13632.30;43487 B13632.31;43516 B13632.32"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (35247) 67108864, degreeTerms% "11750 1;11755 -1;19893 -1;20804 -1;21378 -1;21520 -1;29654 -1;30298 -1;34381 -1;34678 -1;29659 -1;30300 -1;34388 -1;34682 -1;37810 -1;37849 -1;40828 -1;40896 -1;35451 -1;35636 -1;36379 -1;36675 -1;41823 -1;41901 -1;42775 -1;42866 -1;41827 -1;41905 -1;42779 -1;42870 -1;43267 -1;43365 -1;43487 -1;43516 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (170013) 67108864, degreeTerms% "11750 1;11754 -1;21004 -1;21378 -2;21520 -1;33922 -1;34381 -2;34678 -1;33929 -1;34388 -2;34682 -1;40619 -1;40828 -2;40896 -1;35976 -1;36379 -2;36675 -1;42444 -1;42775 -2;42866 -1;42448 -1;42779 -2;42870 -1;43434 -1;43487 -2;43516 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11754 B13632.33;21004 B13632.34;21378 B13632.3;21378 B13632.35;21520 B13632.4;33922 B13632.36;34381 B13632.7;34381 B13632.37;34678 B13632.8;33929 B13632.38;34388 B13632.11;34388 B13632.39;34682 B13632.12;40619 B13632.40;40828 B13632.15;40828 B13632.41;40896 B13632.16;35976 B13632.42;36379 B13632.19;36379 B13632.43;36675 B13632.20;42444 B13632.44;42775 B13632.23;42775 B13632.45;42866 B13632.24;42448 B13632.46;42779 B13632.27;42779 B13632.47;42870 B13632.28;43434 B13632.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-301451) 67108864, degreeTerms% "11750 1;11753 -1;28997 -1;29654 -2;30298 -1;33922 -1;34381 -2;34678 -1;37539 -1;37810 -2;37849 -1;40619 -1;40828 -2;40896 -1;41536 -1;41823 -2;41901 -1;42444 -1;42775 -2;42866 -1;43126 -1;43267 -2;43365 -1;43434 -1;43487 -2;43516 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11753 B13632.33;28997 B13632.51;29654 B13632.5;29654 B13632.52;30298 B13632.6;33922 B13632.36;34381 B13632.7;34381 B13632.37;34678 B13632.8;37539 B13632.53;37810 B13632.13;37810 B13632.54;37849 B13632.73;40619 B13632.40;40828 B13632.15;40828 B13632.41;40896 B13632.16;41536 B13632.55;41823 B13632.21;41823 B13632.56;41901 B13632.22;42444 B13632.44;42775 B13632.23;42775 B13632.45;42866 B13632.24;43126 B13632.57;43267 B13632.29;43267 B13632.58;43365 B13632.30;43434 B13632.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (511) 16777216, degreeTerms% "11750 1;11752 -1;29002 -1;29659 -2;30300 -1;33929 -1;34388 -2;34682 -1;37539 -1;37810 -2;37849 -1;40619 -1;40828 -2;40896 -1;41540 -1;41827 -2;41905 -1;42448 -1;42779 -2;42870 -1;43126 -1;43267 -2;43365 -1;43434 -1;43487 -2;43516 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11752 B13632.33;29002 B13632.69;29659 B13632.9;29659 B13632.65;30300 B13632.10;33929 B13632.38;34388 B13632.11;34388 B13632.39;34682 B13632.12;37539 B13632.53;37810 B13632.13;37810 B13632.54;37849 B13632.73;40619 B13632.40;40828 B13632.15;40828 B13632.41;40896 B13632.16;41540 B13632.61;41827 B13632.25;41827 B13632.62;41905 B13632.26;42448 B13632.46;42779 B13632.27;42779 B13632.47;42870 B13632.28;43126 B13632.57;43267 B13632.29;43267 B13632.58;43365 B13632.30;43434 B13632.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (26999) 33554432, degreeTerms% "11750 1;11751 -1;35190 -1;35451 -2;35636 -1;35976 -1;36379 -2;36675 -1;41536 -1;41823 -2;41901 -1;42444 -1;42775 -2;42866 -1;41540 -1;41827 -2;41905 -1;42448 -1;42779 -2;42870 -1;43126 -1;43267 -2;43365 -1;43434 -1;43487 -2;43516 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11751 B13632.33;35190 B13632.59;35451 B13632.17;35451 B13632.60;35636 B13632.18;35976 B13632.42;36379 B13632.19;36379 B13632.43;36675 B13632.20;41536 B13632.55;41823 B13632.21;41823 B13632.56;41901 B13632.22;42444 B13632.44;42775 B13632.23;42775 B13632.45;42866 B13632.24;41540 B13632.61;41827 B13632.25;41827 B13632.62;41905 B13632.26;42448 B13632.46;42779 B13632.27;42779 B13632.47;42870 B13632.28;43126 B13632.57;43267 B13632.29;43267 B13632.58;43365 B13632.30;43434 B13632.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-962929) 67108864, degreeTerms% "11756 1;11760 -1;19894 -1;20805 -1;21379 -1;21521 -1;29656 -2;30299 -2;34383 -2;34680 -2;37812 -1;37850 -1;40829 -1;40897 -1;35452 -1;35637 -1;36380 -1;36676 -1;41824 -2;41902 -2;42776 -2;42867 -2;43268 -1;43366 -1;43488 -1;43517 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11760 B13632.0;19894 B13632.1;20805 B13632.2;21379 B13632.3;21521 B13632.4;29656 B13632.5;30299 B13632.6;34383 B13632.7;34680 B13632.8;29656 B13632.9;30299 B13632.10;34383 B13632.11;34680 B13632.12;37812 B13632.13;37850 B13632.14;40829 B13632.15;40897 B13632.16;35452 B13632.17;35637 B13632.18;36380 B13632.19;36676 B13632.20;41824 B13632.21;41902 B13632.22;42776 B13632.23;42867 B13632.24;41824 B13632.25;41902 B13632.26;42776 B13632.27;42867 B13632.28;43268 B13632.29;43366 B13632.30;43488 B13632.31;43517 B13632.32"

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

end EN.Certificate.ReplayDegreeRows.Rows13712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-962929) 67108864, degreeTerms% "11756 1;11760 -1;19894 -1;20805 -1;21379 -1;21521 -1;29656 -2;30299 -2;34383 -2;34680 -2;37812 -1;37850 -1;40829 -1;40897 -1;35452 -1;35637 -1;36380 -1;36676 -1;41824 -2;41902 -2;42776 -2;42867 -2;43268 -1;43366 -1;43488 -1;43517 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11760 B13632.0;19894 B13632.1;20805 B13632.2;21379 B13632.3;21521 B13632.4;29656 B13632.5;30299 B13632.6;34383 B13632.7;34680 B13632.8;29656 B13632.9;30299 B13632.10;34383 B13632.11;34680 B13632.12;37812 B13632.13;37850 B13632.14;40829 B13632.15;40897 B13632.16;35452 B13632.17;35637 B13632.18;36380 B13632.19;36676 B13632.20;41824 B13632.21;41902 B13632.22;42776 B13632.23;42867 B13632.24;41824 B13632.25;41902 B13632.26;42776 B13632.27;42867 B13632.28;43268 B13632.29;43366 B13632.30;43488 B13632.31;43517 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1145481) 67108864, degreeTerms% "11756 1;11759 -1;21005 -1;21379 -2;21521 -1;33924 -2;34383 -4;34680 -2;40620 -1;40829 -2;40897 -1;35977 -1;36380 -2;36676 -1;42445 -2;42776 -4;42867 -2;43435 -1;43488 -2;43517 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11759 B13632.33;21005 B13632.34;21379 B13632.3;21379 B13632.35;21521 B13632.4;33924 B13632.36;34383 B13632.7;34383 B13632.37;34680 B13632.8;33924 B13632.38;34383 B13632.11;34383 B13632.39;34680 B13632.12;40620 B13632.40;40829 B13632.15;40829 B13632.41;40897 B13632.16;35977 B13632.42;36380 B13632.19;36380 B13632.43;36676 B13632.20;42445 B13632.44;42776 B13632.23;42776 B13632.45;42867 B13632.24;42445 B13632.46;42776 B13632.27;42776 B13632.47;42867 B13632.28;43435 B13632.48;43488 B13632.31;43488 B13632.49;43517 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-60869) 8388608, degreeTerms% "11756 1;11758 -1;28999 -1;29656 -2;30299 -1;33924 -1;34383 -2;34680 -1;37541 -1;37812 -2;37850 -1;40620 -1;40829 -2;40897 -1;41537 -1;41824 -2;41902 -1;42445 -1;42776 -2;42867 -1;43127 -1;43268 -2;43366 -1;43435 -1;43488 -2;43517 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11758 B13632.50;28999 B13632.51;29656 B13632.5;29656 B13632.52;30299 B13632.6;33924 B13632.36;34383 B13632.7;34383 B13632.37;34680 B13632.8;37541 B13632.53;37812 B13632.13;37812 B13632.54;37850 B13632.14;40620 B13632.40;40829 B13632.15;40829 B13632.41;40897 B13632.16;41537 B13632.55;41824 B13632.21;41824 B13632.56;41902 B13632.22;42445 B13632.44;42776 B13632.23;42776 B13632.45;42867 B13632.24;43127 B13632.57;43268 B13632.29;43268 B13632.58;43366 B13632.30;43435 B13632.48;43488 B13632.31;43488 B13632.49;43517 B13632.32"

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-60869) 8388608, degreeTerms% "11756 1;11758 -1;28999 -1;29656 -2;30299 -1;33924 -1;34383 -2;34680 -1;37541 -1;37812 -2;37850 -1;40620 -1;40829 -2;40897 -1;41537 -1;41824 -2;41902 -1;42445 -1;42776 -2;42867 -1;43127 -1;43268 -2;43366 -1;43435 -1;43488 -2;43517 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1485571) 67108864, degreeTerms% "11756 1;11757 -1;35191 -1;35452 -2;35637 -1;35977 -1;36380 -2;36676 -1;41537 -2;41824 -4;41902 -2;42445 -2;42776 -4;42867 -2;43127 -1;43268 -2;43366 -1;43435 -1;43488 -2;43517 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11757 B13632.33;35191 B13632.59;35452 B13632.17;35452 B13632.60;35637 B13632.18;35977 B13632.42;36380 B13632.19;36380 B13632.43;36676 B13632.20;41537 B13632.55;41824 B13632.21;41824 B13632.56;41902 B13632.22;42445 B13632.44;42776 B13632.23;42776 B13632.45;42867 B13632.24;41537 B13632.61;41824 B13632.25;41824 B13632.62;41902 B13632.26;42445 B13632.46;42776 B13632.27;42776 B13632.47;42867 B13632.28;43127 B13632.57;43268 B13632.29;43268 B13632.58;43366 B13632.30;43435 B13632.48;43488 B13632.31;43488 B13632.49;43517 B13632.32"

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
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-181242991571855276552089696595439811) 12144133315005644969679264602004652032, degreeTerms% "11761 1;11763 -1;20882 -1;21386 -2;21522 -1;35757 -1;36385 -4;36679 -2;35766 -2;36401 -4;36686 -2;43076 -4;43374 -4;36409 -1;43082 -2;43382 -1;43523 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11763 B13632.100;20882 B13632.101;21386 B13632.102;21386 B13632.103;21522 B13632.104;35757 B13632.105;36385 B13632.106;36385 B13632.107;36679 B13632.108;35766 B13632.109;36401 B13632.110;36401 B13632.111;36686 B13632.112;36385 B13632.113;43076 B13632.114;43076 B13632.115;43374 B13632.116;35766 B13632.117;36401 B13632.118;36401 B13632.119;36686 B13632.120;36385 B13632.121;43076 B13632.122;43076 B13632.123;43374 B13632.124;36409 B13632.125;43082 B13632.126;43082 B13632.127;43382 B13632.128;36679 B13632.129;43374 B13632.130;43374 B13632.131;43523 B13632.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-22297123904851784394552440206421387) 6072066657502822484839632301002326016, degreeTerms% "11761 1;11762 -1;20889 -1;21386 -1;21397 -1;21522 -1;35766 -1;36385 -1;36409 -1;36679 -1;35771 -2;36401 -4;36412 -3;36686 -3;43076 -2;43082 -3;43374 -3;43086 -1;43382 -2;43523 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11762 B13632.133;20889 B13632.134;21386 B13632.102;21397 B13632.135;21522 B13632.104;35766 B13632.136;36385 B13632.106;36409 B13632.137;36679 B13632.108;35771 B13632.138;36401 B13632.110;36412 B13632.139;36686 B13632.112;36401 B13632.140;43076 B13632.114;43082 B13632.141;43374 B13632.116;35771 B13632.142;36401 B13632.118;36412 B13632.143;36686 B13632.120;36401 B13632.144;43076 B13632.122;43082 B13632.145;43374 B13632.124;36412 B13632.146;43082 B13632.126;43086 B13632.147;43382 B13632.128;36686 B13632.148;43374 B13632.130;43382 B13632.149;43523 B13632.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-246433) 67108864, degreeTerms% "11761 1;11762 -1;20889 -1;21386 -1;21397 -1;21522 -1;35766 -1;36385 -1;36409 -1;36679 -1;35771 -2;36401 -4;36412 -3;36686 -3;43076 -2;43082 -3;43374 -3;43086 -1;43382 -2;43523 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1001555) 67108864, degreeTerms% "11761 1;11763 -1;20882 -1;35757 -1;35766 -2;36385 -4;36409 -1;36679 -2;21386 -2;36401 -4;43076 -4;43082 -2;43374 -4;21522 -1;36686 -2;43382 -1;43523 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11763 B13632.100;20882 B13632.101;21386 B13632.102;21386 B13632.103;21522 B13632.104;35757 B13632.105;36385 B13632.106;36385 B13632.107;36679 B13632.108;35766 B13632.109;36401 B13632.110;36401 B13632.111;36686 B13632.112;36385 B13632.113;43076 B13632.114;43076 B13632.115;43374 B13632.116;35766 B13632.117;36401 B13632.118;36401 B13632.119;36686 B13632.120;36385 B13632.121;43076 B13632.122;43076 B13632.123;43374 B13632.124;36409 B13632.125;43082 B13632.126;43082 B13632.127;43382 B13632.128;36679 B13632.129;43374 B13632.130;43374 B13632.131;43523 B13632.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-246433) 67108864, degreeTerms% "11761 1;11762 -1;20889 -1;35766 -1;35771 -2;36401 -4;36412 -3;36686 -3;21386 -1;36385 -1;43076 -2;43082 -3;43374 -3;21397 -1;36409 -1;43086 -1;43382 -2;21522 -1;36679 -1;43523 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11762 B13632.133;20889 B13632.134;21386 B13632.102;21397 B13632.135;21522 B13632.104;35766 B13632.136;36385 B13632.106;36409 B13632.137;36679 B13632.108;35771 B13632.138;36401 B13632.110;36412 B13632.139;36686 B13632.112;36401 B13632.140;43076 B13632.114;43082 B13632.141;43374 B13632.116;35771 B13632.142;36401 B13632.118;36412 B13632.143;36686 B13632.120;36401 B13632.144;43076 B13632.122;43082 B13632.145;43374 B13632.124;36412 B13632.146;43082 B13632.126;43086 B13632.147;43382 B13632.128;36686 B13632.148;43374 B13632.130;43382 B13632.149;43523 B13632.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-246433) 67108864, degreeTerms% "11761 1;11762 -1;20889 -1;35766 -1;35771 -2;36401 -4;36412 -3;36686 -3;21386 -1;36385 -1;43076 -2;43082 -3;43374 -3;21397 -1;36409 -1;43086 -1;43382 -2;21522 -1;36679 -1;43523 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-619510909768681504751366450859162041) 13856374333745918986868891555570122752, degreeTerms% "11764 1;11768 -1;20883 -1;21387 -2;21523 -1;35759 -2;36387 -4;36681 -2;36388 -1;43077 -2;43375 -1;35767 -1;36402 -2;36687 -1;36391 -2;43078 -4;43376 -2;36682 -1;43377 -2;43524 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11768 B13632.150;20883 B13632.101;21387 B13632.102;21387 B13632.103;21523 B13632.104;35759 B13632.105;36387 B13632.106;36387 B13632.107;36681 B13632.108;35759 B13632.109;36387 B13632.110;36387 B13632.111;36681 B13632.112;36388 B13632.113;43077 B13632.114;43077 B13632.115;43375 B13632.116;35767 B13632.117;36402 B13632.118;36402 B13632.119;36687 B13632.120;36391 B13632.121;43078 B13632.122;43078 B13632.123;43376 B13632.124;36391 B13632.125;43078 B13632.126;43078 B13632.127;43376 B13632.128;36682 B13632.129;43377 B13632.130;43377 B13632.131;43524 B13632.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1082025199780500264158898256139844295) 13856374333745918986868891555570122752, degreeTerms% "11764 1;11767 -1;20890 -1;21387 -1;21398 -1;21523 -1;35769 -2;36387 -2;36410 -2;36681 -2;36403 -1;43077 -1;43083 -1;43375 -1;35772 -1;36402 -1;36413 -1;36687 -1;36406 -2;43078 -2;43085 -2;43376 -2;36688 -1;43377 -1;43383 -1;43524 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11767 B13632.151;20890 B13632.134;21387 B13632.102;21398 B13632.135;21523 B13632.104;35769 B13632.136;36387 B13632.106;36410 B13632.137;36681 B13632.108;35769 B13632.152;36387 B13632.110;36410 B13632.139;36681 B13632.112;36403 B13632.140;43077 B13632.114;43083 B13632.141;43375 B13632.116;35772 B13632.142;36402 B13632.118;36413 B13632.143;36687 B13632.120;36406 B13632.144;43078 B13632.122;43085 B13632.145;43376 B13632.124;36406 B13632.146;43078 B13632.126;43085 B13632.153;43376 B13632.128;36688 B13632.148;43377 B13632.130;43383 B13632.149;43524 B13632.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5240441) 67108864, degreeTerms% "11764 1;11767 -1;20890 -1;21387 -1;21398 -1;21523 -1;35769 -2;36387 -2;36410 -2;36681 -2;36403 -1;43077 -1;43083 -1;43375 -1;35772 -1;36402 -1;36413 -1;36687 -1;36406 -2;43078 -2;43085 -2;43376 -2;36688 -1;43377 -1;43383 -1;43524 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (133019206025689983377534882709340333) 2309395722290986497811481925928353792, degreeTerms% "11764 1;11766 -1;20885 -1;35759 -1;35769 -2;36387 -2;36410 -1;36681 -1;21389 -1;36388 -1;36403 -2;43077 -2;43083 -1;43375 -1;21392 -1;36391 -1;36406 -2;43078 -2;43085 -1;43376 -1;21524 -1;36682 -1;36688 -2;43377 -2;43383 -1;43524 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11766 B13632.154;20885 B13632.155;35759 B13632.105;35769 B13632.136;36387 B13632.106;35769 B13632.156;36387 B13632.107;36410 B13632.137;36681 B13632.108;21389 B13632.157;36388 B13632.113;36403 B13632.140;43077 B13632.114;36403 B13632.158;43077 B13632.115;43083 B13632.141;43375 B13632.116;21392 B13632.159;36391 B13632.121;36406 B13632.144;43078 B13632.122;36406 B13632.160;43078 B13632.123;43085 B13632.145;43376 B13632.124;21524 B13632.161;36682 B13632.129;36688 B13632.148;43377 B13632.130;36688 B13632.162;43377 B13632.131;43383 B13632.149;43524 B13632.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (60397) 1048576, degreeTerms% "11764 1;11766 -1;20885 -1;35759 -1;35769 -2;36387 -2;36410 -1;36681 -1;21389 -1;36388 -1;36403 -2;43077 -2;43083 -1;43375 -1;21392 -1;36391 -1;36406 -2;43078 -2;43085 -1;43376 -1;21524 -1;36682 -1;36688 -2;43377 -2;43383 -1;43524 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1360899149087142398914960336190677331) 13856374333745918986868891555570122752, degreeTerms% "11764 1;11765 -1;20891 -1;35767 -1;35772 -2;36402 -2;36413 -1;36687 -1;21392 -2;36391 -2;36406 -4;43078 -4;43085 -2;43376 -2;21524 -1;36682 -1;36688 -2;43377 -2;43383 -1;43524 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11765 B13632.150;20891 B13632.163;35767 B13632.117;35772 B13632.142;36402 B13632.118;35772 B13632.164;36402 B13632.119;36413 B13632.143;36687 B13632.120;21392 B13632.159;36391 B13632.121;36406 B13632.144;43078 B13632.122;36406 B13632.160;43078 B13632.123;43085 B13632.145;43376 B13632.124;21392 B13632.165;36391 B13632.125;36406 B13632.146;43078 B13632.126;36406 B13632.166;43078 B13632.127;43085 B13632.153;43376 B13632.128;21524 B13632.161;36682 B13632.129;36688 B13632.148;43377 B13632.130;36688 B13632.162;43377 B13632.131;43383 B13632.149;43524 B13632.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (6163923084515414207495146749089) 283953734451123385935261518004224, degreeTerms% "11769 1;11771 -1;20886 -1;21390 -1;21393 -1;21525 -1;35760 -1;36390 -3;36392 -2;36684 -3;35768 -1;36405 -2;43079 -1;43080 -3;43378 -2;35770 -1;36404 -1;36407 -1;36689 -1;43081 -1;43379 -3;43084 -1;43525 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;36405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B13632.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B13632.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (728381) 33554432, degreeTerms% "11769 1;11771 -1;20886 -1;21390 -1;21393 -1;21525 -1;35768 -1;36390 -3;36405 -2;36684 -3;35760 -1;36392 -2;43079 -1;43080 -3;43378 -2;35770 -1;36404 -1;36407 -1;36689 -1;43084 -1;43379 -3;43081 -1;43525 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;36405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B13632.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B13632.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1951540968726761964897388908143) 20282409603651670423947251286016, degreeTerms% "11769 1;11770 -1;20892 -1;21393 -2;21525 -1;35770 -2;36392 -2;36405 -2;36684 -2;36404 -1;43080 -2;43378 -1;35773 -1;36407 -4;36689 -2;43081 -2;43084 -2;43379 -4;43525 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11770 B13632.100;20892 B13632.173;21393 B13632.103;21393 B13632.174;21525 B13632.104;35770 B13632.156;36392 B13632.107;36405 B13632.137;36684 B13632.108;35770 B13632.175;36405 B13632.111;36392 B13632.139;36684 B13632.169;36404 B13632.158;43080 B13632.170;43080 B13632.176;43378 B13632.116;35773 B13632.164;36407 B13632.119;36407 B13632.177;36689 B13632.120;36407 B13632.160;43081 B13632.123;43084 B13632.178;43379 B13632.124;36407 B13632.179;43084 B13632.127;43081 B13632.147;43379 B13632.172;36689 B13632.162;43379 B13632.131;43379 B13632.180;43525 B13632.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (728381) 33554432, degreeTerms% "11769 1;11771 -1;20886 -1;35760 -1;35768 -1;36390 -3;35770 -1;36392 -2;36405 -2;36684 -3;21390 -1;43079 -1;36404 -1;43080 -3;43378 -2;21393 -1;36407 -1;43081 -1;43084 -1;43379 -3;21525 -1;36689 -1;43525 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;36405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B13632.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B13632.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (728381) 33554432, degreeTerms% "11769 1;11771 -1;20886 -1;35768 -1;35760 -1;36390 -3;35770 -1;36405 -2;36392 -2;36684 -3;21390 -1;43079 -1;36404 -1;43080 -3;43378 -2;21393 -1;36407 -1;43084 -1;43081 -1;43379 -3;21525 -1;36689 -1;43525 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;36405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B13632.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B13632.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6457107) 67108864, degreeTerms% "11769 1;11770 -1;20892 -1;35770 -2;36404 -1;35773 -1;36407 -4;36689 -2;21393 -2;36392 -2;36405 -2;43080 -2;43081 -2;43084 -2;43379 -4;21525 -1;36684 -2;43378 -1;43525 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11770 B13632.100;20892 B13632.173;21393 B13632.103;21393 B13632.174;21525 B13632.104;35770 B13632.156;36392 B13632.107;36405 B13632.137;36684 B13632.108;35770 B13632.175;36405 B13632.111;36392 B13632.139;36684 B13632.169;36404 B13632.158;43080 B13632.170;43080 B13632.176;43378 B13632.116;35773 B13632.164;36407 B13632.119;36407 B13632.177;36689 B13632.120;36407 B13632.160;43081 B13632.123;43084 B13632.178;43379 B13632.124;36407 B13632.179;43084 B13632.127;43081 B13632.147;43379 B13632.172;36689 B13632.162;43379 B13632.131;43379 B13632.180;43525 B13632.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11772 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-113143) 33554432, degreeTerms% "11772 1;11775 -1;20893 -1;21399 -1;21416 -1;21526 -1;35774 -3;36416 -3;36454 -3;36692 -3;42379 -3;43087 -3;43128 -3;43387 -3;43385 -1;43526 -1;43553 -1;43591 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11775 B13632.181;20893 B13632.182;21399 B13632.183;21416 B13632.184;21526 B13632.185;35774 B13632.186;36416 B13632.187;36454 B13632.188;36692 B13632.189;35774 B13632.190;36416 B13632.191;36454 B13632.192;36692 B13632.193;42379 B13632.194;43087 B13632.195;43128 B13632.196;43387 B13632.197;35774 B13632.198;36416 B13632.199;36454 B13632.200;36692 B13632.201;42379 B13632.202;43087 B13632.203;43128 B13632.204;43387 B13632.205;42379 B13632.206;43087 B13632.207;43128 B13632.208;43387 B13632.209;43385 B13632.210;43526 B13632.211;43553 B13632.212;43591 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-113143) 33554432, degreeTerms% "11772 1;11775 -1;20893 -1;21399 -1;21416 -1;21526 -1;35774 -3;36416 -3;36454 -3;36692 -3;42379 -3;43087 -3;43128 -3;43387 -3;43385 -1;43526 -1;43553 -1;43591 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11772 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (8343) 33554432, degreeTerms% "11772 1;11774 -1;21035 -1;21416 -2;21526 -1;36018 -3;36454 -6;36692 -3;42936 -3;43128 -6;43387 -3;43539 -1;43553 -2;43591 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11774 B13632.214;21035 B13632.215;21416 B13632.184;21416 B13632.216;21526 B13632.185;36018 B13632.217;36454 B13632.188;36454 B13632.218;36692 B13632.189;36018 B13632.219;36454 B13632.192;36454 B13632.220;36692 B13632.193;42936 B13632.221;43128 B13632.196;43128 B13632.222;43387 B13632.197;36018 B13632.223;36454 B13632.200;36454 B13632.224;36692 B13632.201;42936 B13632.225;43128 B13632.204;43128 B13632.226;43387 B13632.205;42936 B13632.227;43128 B13632.208;43128 B13632.228;43387 B13632.209;43539 B13632.229;43553 B13632.212;43553 B13632.230;43591 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11772 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-15981) 2097152, degreeTerms% "11772 1;11773 -1;30658 -1;35774 -2;36416 -1;36018 -1;36454 -2;36692 -1;34421 -2;42379 -4;43087 -2;42936 -2;43128 -4;43387 -2;36691 -1;43385 -2;43526 -1;43539 -1;43553 -2;43591 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11773 B13632.231;30658 B13632.232;35774 B13632.186;35774 B13632.233;36416 B13632.187;36018 B13632.217;36454 B13632.188;36454 B13632.218;36692 B13632.189;34421 B13632.234;42379 B13632.194;42379 B13632.235;43087 B13632.195;42936 B13632.221;43128 B13632.196;43128 B13632.222;43387 B13632.197;34421 B13632.236;42379 B13632.202;42379 B13632.237;43087 B13632.203;42936 B13632.225;43128 B13632.204;43128 B13632.226;43387 B13632.205;36691 B13632.238;43385 B13632.210;43385 B13632.239;43526 B13632.211;43539 B13632.229;43553 B13632.212;43553 B13632.230;43591 B13632.213"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-15981) 2097152, degreeTerms% "11772 1;11773 -1;30658 -1;35774 -2;36416 -1;36018 -1;36454 -2;36692 -1;34421 -2;42379 -4;43087 -2;42936 -2;43128 -4;43387 -2;36691 -1;43385 -2;43526 -1;43539 -1;43553 -2;43591 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-15981) 2097152, degreeTerms% "11772 1;11773 -1;30658 -1;35774 -2;36416 -1;36018 -1;36454 -2;36692 -1;34421 -2;42379 -4;43087 -2;42936 -2;43128 -4;43387 -2;36691 -1;43385 -2;43526 -1;43539 -1;43553 -2;43591 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1686277) 67108864, degreeTerms% "11776 1;11781 -1;20894 -1;21400 -1;21417 -1;21527 -1;35775 -1;36417 -1;36455 -1;36693 -1;35777 -2;36419 -2;36457 -2;36694 -2;42343 -2;43089 -2;43130 -2;43389 -2;42375 -1;43090 -1;43131 -1;43390 -1;43373 -1;43528 -1;43554 -1;43592 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11781 B13632.214;20894 B13632.182;21400 B13632.183;21417 B13632.184;21527 B13632.185;35775 B13632.186;36417 B13632.187;36455 B13632.188;36693 B13632.189;35777 B13632.190;36419 B13632.191;36457 B13632.192;36694 B13632.193;42343 B13632.194;43089 B13632.195;43130 B13632.196;43389 B13632.197;35777 B13632.198;36419 B13632.199;36457 B13632.200;36694 B13632.201;42343 B13632.202;43089 B13632.203;43130 B13632.204;43389 B13632.205;42375 B13632.206;43090 B13632.207;43131 B13632.208;43390 B13632.209;43373 B13632.210;43528 B13632.211;43554 B13632.212;43592 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (503387) 67108864, degreeTerms% "11776 1;11780 -1;20896 -1;21400 -1;21421 -1;21527 -1;35778 -1;36417 -1;36461 -1;36693 -1;35779 -2;36419 -2;36462 -2;36694 -2;42354 -2;43089 -2;43135 -2;43389 -2;42381 -1;43090 -1;43136 -1;43390 -1;43380 -1;43528 -1;43558 -1;43592 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11780 B13632.214;20896 B13632.240;21400 B13632.183;21421 B13632.216;21527 B13632.185;35778 B13632.233;36417 B13632.187;36461 B13632.218;36693 B13632.189;35779 B13632.241;36419 B13632.191;36462 B13632.220;36694 B13632.193;42354 B13632.235;43089 B13632.195;43135 B13632.222;43389 B13632.197;35779 B13632.242;36419 B13632.199;36462 B13632.224;36694 B13632.201;42354 B13632.237;43089 B13632.203;43135 B13632.226;43389 B13632.205;42381 B13632.243;43090 B13632.207;43136 B13632.228;43390 B13632.209;43380 B13632.239;43528 B13632.211;43558 B13632.230;43592 B13632.213"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-253759) 67108864, degreeTerms% "11776 1;11779 -1;21036 -1;21417 -1;21421 -1;21527 -1;36019 -1;36455 -1;36461 -1;36693 -1;36020 -2;36457 -2;36462 -2;36694 -2;42937 -2;43130 -2;43135 -2;43389 -2;42938 -1;43131 -1;43136 -1;43390 -1;43540 -1;43554 -1;43558 -1;43592 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11779 B13632.214;21036 B13632.215;21417 B13632.184;21421 B13632.216;21527 B13632.185;36019 B13632.217;36455 B13632.188;36461 B13632.218;36693 B13632.189;36020 B13632.219;36457 B13632.192;36462 B13632.220;36694 B13632.193;42937 B13632.221;43130 B13632.196;43135 B13632.222;43389 B13632.197;36020 B13632.223;36457 B13632.200;36462 B13632.224;36694 B13632.201;42937 B13632.225;43130 B13632.204;43135 B13632.226;43389 B13632.205;42938 B13632.227;43131 B13632.208;43136 B13632.228;43390 B13632.209;43540 B13632.229;43554 B13632.212;43558 B13632.230;43592 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13744
end
