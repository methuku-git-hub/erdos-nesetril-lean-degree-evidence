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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12864
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-437103) 16777216, degreeTerms% "10837 1;10842 -1;19677 -1;20627 -1;21264 -1;21370 -1;29061 -1;29617 -1;31869 -1;32011 -1;29429 -1;30174 -1;33988 -1;34328 -1;37669 -1;37784 -1;40136 -1;40301 -1;32817 -1;33057 -1;33990 -1;34347 -1;39392 -1;39757 -1;40146 -1;40308 -1;41292 -1;41427 -1;41992 -1;42043 -1;42605 -1;42725 -1;42811 -1;42858 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10842 B12864.0;19677 B12864.1;20627 B12864.2;21264 B12864.3;21370 B12864.4;29061 B12864.5;29617 B12864.6;31869 B12864.7;32011 B12864.8;29429 B12864.9;30174 B12864.10;33988 B12864.11;34328 B12864.12;37669 B12864.13;37784 B12864.14;40136 B12864.15;40301 B12864.16;32817 B12864.17;33057 B12864.18;33990 B12864.19;34347 B12864.20;39392 B12864.21;39757 B12864.22;40146 B12864.23;40308 B12864.24;41292 B12864.25;41427 B12864.26;41992 B12864.27;42043 B12864.28;42605 B12864.29;42725 B12864.30;42811 B12864.31;42858 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-505417) 33554432, degreeTerms% "10837 1;10841 -1;19678 -1;20634 -1;21264 -1;21370 -1;29062 -1;29625 -1;31869 -1;32011 -1;32800 -1;33041 -1;33988 -1;34328 -1;39383 -1;39748 -1;40136 -1;40301 -1;29432 -1;30201 -1;33990 -1;34347 -1;37670 -1;37790 -1;40146 -1;40308 -1;41302 -1;41433 -1;41992 -1;42043 -1;42615 -1;42735 -1;42811 -1;42858 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10841 B12864.0;19678 B12864.33;20634 B12864.34;21264 B12864.3;21370 B12864.4;29062 B12864.35;29625 B12864.36;31869 B12864.7;32011 B12864.8;32800 B12864.37;33041 B12864.38;33988 B12864.11;34328 B12864.12;39383 B12864.39;39748 B12864.40;40136 B12864.15;40301 B12864.16;29432 B12864.41;30201 B12864.42;33990 B12864.19;34347 B12864.20;37670 B12864.43;37790 B12864.44;40146 B12864.23;40308 B12864.24;41302 B12864.45;41433 B12864.46;41992 B12864.27;42043 B12864.28;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-675371) 16777216, degreeTerms% "10837 1;10840 -1;26490 -1;27385 -1;29061 -1;29617 -1;29062 -1;29625 -1;31869 -1;32011 -1;37154 -1;37465 -1;37669 -1;37784 -1;39383 -1;39748 -1;40136 -1;40301 -1;37171 -1;37472 -1;39392 -1;39757 -1;37670 -1;37790 -1;40146 -1;40308 -1;42248 -1;42308 -1;42605 -1;42725 -1;42615 -1;42735 -1;42811 -1;42858 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10840 B12864.0;26490 B12864.49;27385 B12864.50;29061 B12864.5;29617 B12864.6;29062 B12864.35;29625 B12864.36;31869 B12864.7;32011 B12864.8;37154 B12864.51;37465 B12864.52;37669 B12864.13;37784 B12864.14;39383 B12864.39;39748 B12864.40;40136 B12864.15;40301 B12864.16;37171 B12864.53;37472 B12864.54;39392 B12864.21;39757 B12864.22;37670 B12864.43;37790 B12864.44;40146 B12864.23;40308 B12864.24;42248 B12864.55;42308 B12864.56;42605 B12864.29;42725 B12864.30;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1390107) 33554432, degreeTerms% "10837 1;10839 -1;28205 -1;28858 -1;29429 -1;30174 -1;32800 -1;33041 -1;33988 -1;34328 -1;37154 -1;37465 -1;37669 -1;37784 -1;39383 -1;39748 -1;40136 -1;40301 -1;40926 -1;41093 -1;41292 -1;41427 -1;41302 -1;41433 -1;41992 -1;42043 -1;42248 -1;42308 -1;42605 -1;42725 -1;42615 -1;42735 -1;42811 -1;42858 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10839 B12864.0;28205 B12864.57;28858 B12864.58;29429 B12864.9;30174 B12864.10;32800 B12864.37;33041 B12864.38;33988 B12864.11;34328 B12864.12;37154 B12864.51;37465 B12864.52;37669 B12864.13;37784 B12864.14;39383 B12864.39;39748 B12864.40;40136 B12864.15;40301 B12864.16;40926 B12864.59;41093 B12864.60;41292 B12864.25;41427 B12864.26;41302 B12864.45;41433 B12864.46;41992 B12864.27;42043 B12864.28;42248 B12864.55;42308 B12864.56;42605 B12864.29;42725 B12864.30;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1514301) 33554432, degreeTerms% "10837 1;10838 -1;28229 -1;28892 -1;32817 -1;33057 -1;29432 -1;30201 -1;33990 -1;34347 -1;37171 -1;37472 -1;39392 -1;39757 -1;37670 -1;37790 -1;40146 -1;40308 -1;40926 -1;41093 -1;41292 -1;41427 -1;41302 -1;41433 -1;41992 -1;42043 -1;42248 -1;42308 -1;42605 -1;42725 -1;42615 -1;42735 -1;42811 -1;42858 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10838 B12864.0;28229 B12864.61;28892 B12864.62;32817 B12864.17;33057 B12864.18;29432 B12864.41;30201 B12864.42;33990 B12864.19;34347 B12864.20;37171 B12864.53;37472 B12864.54;39392 B12864.21;39757 B12864.22;37670 B12864.43;37790 B12864.44;40146 B12864.23;40308 B12864.24;40926 B12864.59;41093 B12864.60;41292 B12864.25;41427 B12864.26;41302 B12864.45;41433 B12864.46;41992 B12864.27;42043 B12864.28;42248 B12864.55;42308 B12864.56;42605 B12864.29;42725 B12864.30;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-125277) 67108864, degreeTerms% "10844 1;10850 -1;18812 -1;20628 -1;20638 -1;21371 -1;27384 -1;29618 -1;29629 -1;32012 -1;28859 -1;30176 -1;33042 -1;34330 -1;37464 -1;37785 -1;39749 -1;40302 -1;28897 -1;33061 -1;30206 -1;34353 -1;37474 -1;39761 -1;37793 -1;40312 -1;41095 -1;41428 -1;41438 -1;42044 -1;42309 -1;42726 -1;42738 -1;42859 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10850 B12864.0;18812 B12864.63;20628 B12864.2;20638 B12864.34;21371 B12864.4;27384 B12864.50;29618 B12864.6;29629 B12864.36;32012 B12864.8;28859 B12864.58;30176 B12864.10;33042 B12864.38;34330 B12864.12;37464 B12864.52;37785 B12864.14;39749 B12864.40;40302 B12864.16;28897 B12864.62;33061 B12864.18;30206 B12864.42;34353 B12864.20;37474 B12864.54;39761 B12864.22;37793 B12864.44;40312 B12864.24;41095 B12864.60;41428 B12864.64;41438 B12864.46;42044 B12864.65;42309 B12864.56;42726 B12864.30;42738 B12864.48;42859 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-117) 1048576, degreeTerms% "10844 1;10849 -1;19686 -1;20628 -1;21268 -1;21371 -1;29052 -1;29618 -1;31870 -1;32012 -1;29439 -1;30176 -1;33999 -1;34330 -1;37658 -1;37785 -1;40138 -1;40302 -1;32822 -1;33061 -1;34017 -1;34353 -1;39396 -1;39761 -1;40151 -1;40312 -1;41295 -1;41428 -1;41995 -1;42044 -1;42606 -1;42726 -1;42812 -1;42859 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10849 B12864.0;19686 B12864.1;20628 B12864.2;21268 B12864.66;21371 B12864.4;29052 B12864.5;29618 B12864.6;31870 B12864.7;32012 B12864.8;29439 B12864.9;30176 B12864.10;33999 B12864.67;34330 B12864.12;37658 B12864.13;37785 B12864.14;40138 B12864.15;40302 B12864.16;32822 B12864.17;33061 B12864.18;34017 B12864.68;34353 B12864.20;39396 B12864.21;39761 B12864.22;40151 B12864.23;40312 B12864.24;41295 B12864.25;41428 B12864.64;41995 B12864.27;42044 B12864.65;42606 B12864.29;42726 B12864.30;42812 B12864.31;42859 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1600901) 67108864, degreeTerms% "10844 1;10848 -1;19721 -1;20638 -1;21268 -1;21371 -1;29075 -1;29629 -1;31870 -1;32012 -1;32801 -1;33042 -1;33999 -1;34330 -1;39384 -1;39749 -1;40138 -1;40302 -1;29484 -1;30206 -1;34017 -1;34353 -1;37685 -1;37793 -1;40151 -1;40312 -1;41307 -1;41438 -1;41995 -1;42044 -1;42618 -1;42738 -1;42812 -1;42859 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10848 B12864.0;19721 B12864.33;20638 B12864.34;21268 B12864.66;21371 B12864.4;29075 B12864.69;29629 B12864.36;31870 B12864.7;32012 B12864.8;32801 B12864.37;33042 B12864.38;33999 B12864.67;34330 B12864.12;39384 B12864.39;39749 B12864.40;40138 B12864.15;40302 B12864.16;29484 B12864.41;30206 B12864.42;34017 B12864.68;34353 B12864.20;37685 B12864.70;37793 B12864.44;40151 B12864.23;40312 B12864.24;41307 B12864.45;41438 B12864.46;41995 B12864.27;42044 B12864.65;42618 B12864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4265) 4194304, degreeTerms% "10844 1;10847 -1;26471 -1;27384 -1;29052 -1;29618 -1;29075 -1;29629 -1;31870 -1;32012 -1;37153 -1;37464 -1;37658 -1;37785 -1;39384 -1;39749 -1;40138 -1;40302 -1;37173 -1;37474 -1;39396 -1;39761 -1;37685 -1;37793 -1;40151 -1;40312 -1;42249 -1;42309 -1;42606 -1;42726 -1;42618 -1;42738 -1;42812 -1;42859 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10847 B12864.0;26471 B12864.49;27384 B12864.50;29052 B12864.5;29618 B12864.6;29075 B12864.69;29629 B12864.36;31870 B12864.7;32012 B12864.8;37153 B12864.51;37464 B12864.52;37658 B12864.13;37785 B12864.14;39384 B12864.39;39749 B12864.40;40138 B12864.15;40302 B12864.16;37173 B12864.53;37474 B12864.54;39396 B12864.21;39761 B12864.22;37685 B12864.70;37793 B12864.44;40151 B12864.23;40312 B12864.24;42249 B12864.55;42309 B12864.56;42606 B12864.29;42726 B12864.30;42618 B12864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-97343) 67108864, degreeTerms% "10844 1;10846 -1;28206 -1;28859 -1;29439 -1;30176 -1;32801 -1;33042 -1;33999 -1;34330 -1;37153 -1;37464 -1;37658 -1;37785 -1;39384 -1;39749 -1;40138 -1;40302 -1;40928 -1;41095 -1;41295 -1;41428 -1;41307 -1;41438 -1;41995 -1;42044 -1;42249 -1;42309 -1;42606 -1;42726 -1;42618 -1;42738 -1;42812 -1;42859 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10846 B12864.0;28206 B12864.57;28859 B12864.58;29439 B12864.9;30176 B12864.10;32801 B12864.37;33042 B12864.38;33999 B12864.67;34330 B12864.12;37153 B12864.51;37464 B12864.52;37658 B12864.13;37785 B12864.14;39384 B12864.39;39749 B12864.40;40138 B12864.15;40302 B12864.16;40928 B12864.59;41095 B12864.60;41295 B12864.25;41428 B12864.64;41307 B12864.45;41438 B12864.46;41995 B12864.27;42044 B12864.65;42249 B12864.55;42309 B12864.56;42606 B12864.29;42726 B12864.30;42618 B12864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-139207) 4194304, degreeTerms% "10844 1;10845 -1;28234 -1;28897 -1;32822 -1;33061 -1;29484 -1;30206 -1;34017 -1;34353 -1;37173 -1;37474 -1;39396 -1;39761 -1;37685 -1;37793 -1;40151 -1;40312 -1;40928 -1;41095 -1;41295 -1;41428 -1;41307 -1;41438 -1;41995 -1;42044 -1;42249 -1;42309 -1;42606 -1;42726 -1;42618 -1;42738 -1;42812 -1;42859 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10845 B12864.0;28234 B12864.61;28897 B12864.62;32822 B12864.17;33061 B12864.18;29484 B12864.41;30206 B12864.42;34017 B12864.68;34353 B12864.20;37173 B12864.53;37474 B12864.54;39396 B12864.21;39761 B12864.22;37685 B12864.70;37793 B12864.44;40151 B12864.23;40312 B12864.24;40928 B12864.59;41095 B12864.60;41295 B12864.25;41428 B12864.64;41307 B12864.45;41438 B12864.46;41995 B12864.27;42044 B12864.65;42249 B12864.55;42309 B12864.56;42606 B12864.29;42726 B12864.30;42618 B12864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-987451) 67108864, degreeTerms% "10851 1;10857 -1;18813 -1;20629 -1;20639 -1;21372 -1;27386 -1;29620 -1;29630 -1;32013 -1;28860 -1;30177 -1;33043 -1;34331 -1;37466 -1;37786 -1;39750 -1;40303 -1;28895 -1;33060 -1;30205 -1;34352 -1;37475 -1;39762 -1;37794 -1;40313 -1;41094 -1;41428 -1;41437 -1;42044 -1;42310 -1;42727 -1;42739 -1;42860 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10857 B12864.0;18813 B12864.63;20629 B12864.2;20639 B12864.34;21372 B12864.4;27386 B12864.50;29620 B12864.6;29630 B12864.36;32013 B12864.8;28860 B12864.58;30177 B12864.10;33043 B12864.38;34331 B12864.12;37466 B12864.52;37786 B12864.14;39750 B12864.40;40303 B12864.16;28895 B12864.62;33060 B12864.18;30205 B12864.42;34352 B12864.20;37475 B12864.54;39762 B12864.22;37794 B12864.44;40313 B12864.24;41094 B12864.60;41428 B12864.26;41437 B12864.46;42044 B12864.28;42310 B12864.56;42727 B12864.30;42739 B12864.48;42860 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1159179) 67108864, degreeTerms% "10851 1;10856 -1;19694 -1;20629 -1;21273 -1;21372 -1;29069 -1;29620 -1;31872 -1;32013 -1;29456 -1;30177 -1;34000 -1;34331 -1;37678 -1;37786 -1;40139 -1;40303 -1;32820 -1;33060 -1;34016 -1;34352 -1;39397 -1;39762 -1;40152 -1;40313 -1;41294 -1;41428 -1;41994 -1;42044 -1;42607 -1;42727 -1;42813 -1;42860 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10856 B12864.0;19694 B12864.1;20629 B12864.2;21273 B12864.71;21372 B12864.4;29069 B12864.72;29620 B12864.6;31872 B12864.7;32013 B12864.8;29456 B12864.9;30177 B12864.10;34000 B12864.67;34331 B12864.12;37678 B12864.73;37786 B12864.14;40139 B12864.15;40303 B12864.16;32820 B12864.17;33060 B12864.18;34016 B12864.68;34352 B12864.20;39397 B12864.21;39762 B12864.22;40152 B12864.23;40313 B12864.24;41294 B12864.25;41428 B12864.26;41994 B12864.27;42044 B12864.28;42607 B12864.29;42727 B12864.30;42813 B12864.31;42860 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1247589) 67108864, degreeTerms% "10851 1;10855 -1;19722 -1;20639 -1;21273 -1;21372 -1;29076 -1;29630 -1;31872 -1;32013 -1;32802 -1;33043 -1;34000 -1;34331 -1;39385 -1;39750 -1;40139 -1;40303 -1;29482 -1;30205 -1;34016 -1;34352 -1;37686 -1;37794 -1;40152 -1;40313 -1;41306 -1;41437 -1;41994 -1;42044 -1;42619 -1;42739 -1;42813 -1;42860 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10855 B12864.0;19722 B12864.33;20639 B12864.34;21273 B12864.71;21372 B12864.4;29076 B12864.69;29630 B12864.36;31872 B12864.7;32013 B12864.8;32802 B12864.37;33043 B12864.38;34000 B12864.67;34331 B12864.12;39385 B12864.39;39750 B12864.40;40139 B12864.15;40303 B12864.16;29482 B12864.41;30205 B12864.42;34016 B12864.68;34352 B12864.20;37686 B12864.70;37794 B12864.44;40152 B12864.23;40313 B12864.24;41306 B12864.45;41437 B12864.46;41994 B12864.27;42044 B12864.28;42619 B12864.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1269241) 67108864, degreeTerms% "10851 1;10854 -1;26491 -1;27386 -1;29069 -1;29620 -1;29076 -1;29630 -1;31872 -1;32013 -1;37155 -1;37466 -1;37678 -1;37786 -1;39385 -1;39750 -1;40139 -1;40303 -1;37175 -1;37475 -1;39397 -1;39762 -1;37686 -1;37794 -1;40152 -1;40313 -1;42250 -1;42310 -1;42607 -1;42727 -1;42619 -1;42739 -1;42813 -1;42860 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10854 B12864.0;26491 B12864.49;27386 B12864.50;29069 B12864.72;29620 B12864.6;29076 B12864.69;29630 B12864.36;31872 B12864.7;32013 B12864.8;37155 B12864.51;37466 B12864.52;37678 B12864.73;37786 B12864.14;39385 B12864.39;39750 B12864.40;40139 B12864.15;40303 B12864.16;37175 B12864.53;37475 B12864.54;39397 B12864.21;39762 B12864.22;37686 B12864.70;37794 B12864.44;40152 B12864.23;40313 B12864.24;42250 B12864.55;42310 B12864.56;42607 B12864.29;42727 B12864.30;42619 B12864.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-930557) 67108864, degreeTerms% "10851 1;10853 -1;28207 -1;28860 -1;29456 -1;30177 -1;32802 -1;33043 -1;34000 -1;34331 -1;37155 -1;37466 -1;37678 -1;37786 -1;39385 -1;39750 -1;40139 -1;40303 -1;40927 -1;41094 -1;41294 -1;41428 -1;41306 -1;41437 -1;41994 -1;42044 -1;42250 -1;42310 -1;42607 -1;42727 -1;42619 -1;42739 -1;42813 -1;42860 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10853 B12864.0;28207 B12864.57;28860 B12864.58;29456 B12864.9;30177 B12864.10;32802 B12864.37;33043 B12864.38;34000 B12864.67;34331 B12864.12;37155 B12864.51;37466 B12864.52;37678 B12864.73;37786 B12864.14;39385 B12864.39;39750 B12864.40;40139 B12864.15;40303 B12864.16;40927 B12864.59;41094 B12864.60;41294 B12864.25;41428 B12864.26;41306 B12864.45;41437 B12864.46;41994 B12864.27;42044 B12864.28;42250 B12864.55;42310 B12864.56;42607 B12864.29;42727 B12864.30;42619 B12864.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1494089) 67108864, degreeTerms% "10851 1;10852 -1;28232 -1;28895 -1;32820 -1;33060 -1;29482 -1;30205 -1;34016 -1;34352 -1;37175 -1;37475 -1;39397 -1;39762 -1;37686 -1;37794 -1;40152 -1;40313 -1;40927 -1;41094 -1;41294 -1;41428 -1;41306 -1;41437 -1;41994 -1;42044 -1;42250 -1;42310 -1;42607 -1;42727 -1;42619 -1;42739 -1;42813 -1;42860 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10852 B12864.0;28232 B12864.61;28895 B12864.62;32820 B12864.17;33060 B12864.18;29482 B12864.41;30205 B12864.42;34016 B12864.68;34352 B12864.20;37175 B12864.53;37475 B12864.54;39397 B12864.21;39762 B12864.22;37686 B12864.70;37794 B12864.44;40152 B12864.23;40313 B12864.24;40927 B12864.59;41094 B12864.60;41294 B12864.25;41428 B12864.26;41306 B12864.45;41437 B12864.46;41994 B12864.27;42044 B12864.28;42250 B12864.55;42310 B12864.56;42607 B12864.29;42727 B12864.30;42619 B12864.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (219561) 33554432, degreeTerms% "10858 1;10864 -1;18814 -1;20630 -1;20635 -1;21373 -1;27385 -1;29621 -1;29626 -1;32014 -1;28863 -1;30179 -1;33046 -1;34334 -1;37467 -1;37787 -1;39752 -1;40305 -1;28893 -1;33058 -1;30203 -1;34349 -1;37472 -1;39758 -1;37791 -1;40309 -1;41097 -1;41430 -1;41436 -1;42047 -1;42311 -1;42728 -1;42736 -1;42861 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10864 B12864.0;18814 B12864.63;20630 B12864.2;20635 B12864.34;21373 B12864.4;27385 B12864.74;29621 B12864.6;29626 B12864.36;32014 B12864.8;28863 B12864.58;30179 B12864.10;33046 B12864.38;34334 B12864.12;37467 B12864.52;37787 B12864.14;39752 B12864.40;40305 B12864.16;28893 B12864.62;33058 B12864.18;30203 B12864.42;34349 B12864.20;37472 B12864.75;39758 B12864.22;37791 B12864.44;40309 B12864.24;41097 B12864.60;41430 B12864.26;41436 B12864.46;42047 B12864.28;42311 B12864.56;42728 B12864.30;42736 B12864.48;42861 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (278789) 33554432, degreeTerms% "10858 1;10863 -1;19718 -1;20630 -1;21269 -1;21373 -1;29070 -1;29621 -1;31873 -1;32014 -1;29469 -1;30179 -1;34003 -1;34334 -1;37679 -1;37787 -1;40141 -1;40305 -1;32818 -1;33058 -1;34008 -1;34349 -1;39393 -1;39758 -1;40148 -1;40309 -1;41297 -1;41430 -1;41998 -1;42047 -1;42608 -1;42728 -1;42814 -1;42861 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10863 B12864.0;19718 B12864.1;20630 B12864.2;21269 B12864.76;21373 B12864.4;29070 B12864.72;29621 B12864.6;31873 B12864.7;32014 B12864.8;29469 B12864.9;30179 B12864.10;34003 B12864.67;34334 B12864.12;37679 B12864.73;37787 B12864.14;40141 B12864.15;40305 B12864.16;32818 B12864.17;33058 B12864.18;34008 B12864.19;34349 B12864.20;39393 B12864.21;39758 B12864.22;40148 B12864.23;40309 B12864.24;41297 B12864.25;41430 B12864.26;41998 B12864.27;42047 B12864.28;42608 B12864.29;42728 B12864.30;42814 B12864.31;42861 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-90131) 67108864, degreeTerms% "10858 1;10862 -1;19687 -1;20635 -1;21269 -1;21373 -1;29053 -1;29626 -1;31873 -1;32014 -1;32805 -1;33046 -1;34003 -1;34334 -1;39387 -1;39752 -1;40141 -1;40305 -1;29442 -1;30203 -1;34008 -1;34349 -1;37660 -1;37791 -1;40148 -1;40309 -1;41305 -1;41436 -1;41998 -1;42047 -1;42616 -1;42736 -1;42814 -1;42861 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10862 B12864.0;19687 B12864.33;20635 B12864.34;21269 B12864.76;21373 B12864.4;29053 B12864.35;29626 B12864.36;31873 B12864.7;32014 B12864.8;32805 B12864.37;33046 B12864.38;34003 B12864.67;34334 B12864.12;39387 B12864.39;39752 B12864.40;40141 B12864.15;40305 B12864.16;29442 B12864.41;30203 B12864.42;34008 B12864.19;34349 B12864.20;37660 B12864.43;37791 B12864.44;40148 B12864.23;40309 B12864.24;41305 B12864.45;41436 B12864.46;41998 B12864.27;42047 B12864.28;42616 B12864.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (197627) 67108864, degreeTerms% "10858 1;10861 -1;26472 -1;27385 -1;29070 -1;29621 -1;29053 -1;29626 -1;31873 -1;32014 -1;37156 -1;37467 -1;37679 -1;37787 -1;39387 -1;39752 -1;40141 -1;40305 -1;37170 -1;37472 -1;39393 -1;39758 -1;37660 -1;37791 -1;40148 -1;40309 -1;42251 -1;42311 -1;42608 -1;42728 -1;42616 -1;42736 -1;42814 -1;42861 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10861 B12864.0;26472 B12864.77;27385 B12864.74;29070 B12864.72;29621 B12864.6;29053 B12864.35;29626 B12864.36;31873 B12864.7;32014 B12864.8;37156 B12864.51;37467 B12864.52;37679 B12864.73;37787 B12864.14;39387 B12864.39;39752 B12864.40;40141 B12864.15;40305 B12864.16;37170 B12864.53;37472 B12864.75;39393 B12864.21;39758 B12864.22;37660 B12864.43;37791 B12864.44;40148 B12864.23;40309 B12864.24;42251 B12864.55;42311 B12864.56;42608 B12864.29;42728 B12864.30;42616 B12864.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (170479) 67108864, degreeTerms% "10858 1;10860 -1;28210 -1;28863 -1;29469 -1;30179 -1;32805 -1;33046 -1;34003 -1;34334 -1;37156 -1;37467 -1;37679 -1;37787 -1;39387 -1;39752 -1;40141 -1;40305 -1;40930 -1;41097 -1;41297 -1;41430 -1;41305 -1;41436 -1;41998 -1;42047 -1;42251 -1;42311 -1;42608 -1;42728 -1;42616 -1;42736 -1;42814 -1;42861 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10860 B12864.0;28210 B12864.57;28863 B12864.58;29469 B12864.9;30179 B12864.10;32805 B12864.37;33046 B12864.38;34003 B12864.67;34334 B12864.12;37156 B12864.51;37467 B12864.52;37679 B12864.73;37787 B12864.14;39387 B12864.39;39752 B12864.40;40141 B12864.15;40305 B12864.16;40930 B12864.59;41097 B12864.60;41297 B12864.25;41430 B12864.26;41305 B12864.45;41436 B12864.46;41998 B12864.27;42047 B12864.28;42251 B12864.55;42311 B12864.56;42608 B12864.29;42728 B12864.30;42616 B12864.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-244367) 67108864, degreeTerms% "10858 1;10859 -1;28230 -1;28893 -1;32818 -1;33058 -1;29442 -1;30203 -1;34008 -1;34349 -1;37170 -1;37472 -1;39393 -1;39758 -1;37660 -1;37791 -1;40148 -1;40309 -1;40930 -1;41097 -1;41297 -1;41430 -1;41305 -1;41436 -1;41998 -1;42047 -1;42251 -1;42311 -1;42608 -1;42728 -1;42616 -1;42736 -1;42814 -1;42861 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10859 B12864.0;28230 B12864.61;28893 B12864.62;32818 B12864.17;33058 B12864.18;29442 B12864.41;30203 B12864.42;34008 B12864.19;34349 B12864.20;37170 B12864.53;37472 B12864.75;39393 B12864.21;39758 B12864.22;37660 B12864.43;37791 B12864.44;40148 B12864.23;40309 B12864.24;40930 B12864.59;41097 B12864.60;41297 B12864.25;41430 B12864.26;41305 B12864.45;41436 B12864.46;41998 B12864.27;42047 B12864.28;42251 B12864.55;42311 B12864.56;42608 B12864.29;42728 B12864.30;42616 B12864.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-468115) 33554432, degreeTerms% "10865 1;10871 -1;18815 -1;20631 -1;20636 -1;21374 -1;27387 -1;29622 -1;29628 -1;32015 -1;28861 -1;30178 -1;33044 -1;34333 -1;37469 -1;37788 -1;39753 -1;40306 -1;28894 -1;33059 -1;30204 -1;34350 -1;37473 -1;39759 -1;37792 -1;40310 -1;41096 -1;41429 -1;41435 -1;42046 -1;42312 -1;42729 -1;42737 -1;42862 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10871 B12864.0;18815 B12864.63;20631 B12864.2;20636 B12864.34;21374 B12864.4;27387 B12864.50;29622 B12864.6;29628 B12864.36;32015 B12864.8;28861 B12864.58;30178 B12864.10;33044 B12864.38;34333 B12864.12;37469 B12864.52;37788 B12864.14;39753 B12864.40;40306 B12864.16;28894 B12864.62;33059 B12864.18;30204 B12864.42;34350 B12864.20;37473 B12864.54;39759 B12864.22;37792 B12864.44;40310 B12864.24;41096 B12864.60;41429 B12864.26;41435 B12864.46;42046 B12864.28;42312 B12864.56;42729 B12864.30;42737 B12864.48;42862 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1156367) 33554432, degreeTerms% "10865 1;10870 -1;19719 -1;20631 -1;21274 -1;21374 -1;29071 -1;29622 -1;31875 -1;32015 -1;29467 -1;30178 -1;34002 -1;34333 -1;37680 -1;37788 -1;40142 -1;40306 -1;32819 -1;33059 -1;34014 -1;34350 -1;39394 -1;39759 -1;40149 -1;40310 -1;41296 -1;41429 -1;41997 -1;42046 -1;42609 -1;42729 -1;42815 -1;42862 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10870 B12864.0;19719 B12864.1;20631 B12864.2;21274 B12864.71;21374 B12864.4;29071 B12864.72;29622 B12864.6;31875 B12864.7;32015 B12864.8;29467 B12864.9;30178 B12864.10;34002 B12864.67;34333 B12864.12;37680 B12864.73;37788 B12864.14;40142 B12864.15;40306 B12864.16;32819 B12864.17;33059 B12864.18;34014 B12864.68;34350 B12864.20;39394 B12864.21;39759 B12864.22;40149 B12864.23;40310 B12864.24;41296 B12864.25;41429 B12864.26;41997 B12864.27;42046 B12864.28;42609 B12864.29;42729 B12864.30;42815 B12864.31;42862 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-504995) 33554432, degreeTerms% "10865 1;10869 -1;19695 -1;20636 -1;21274 -1;21374 -1;29074 -1;29628 -1;31875 -1;32015 -1;32803 -1;33044 -1;34002 -1;34333 -1;39388 -1;39753 -1;40142 -1;40306 -1;29459 -1;30204 -1;34014 -1;34350 -1;37684 -1;37792 -1;40149 -1;40310 -1;41304 -1;41435 -1;41997 -1;42046 -1;42617 -1;42737 -1;42815 -1;42862 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10869 B12864.0;19695 B12864.33;20636 B12864.34;21274 B12864.71;21374 B12864.4;29074 B12864.69;29628 B12864.36;31875 B12864.7;32015 B12864.8;32803 B12864.37;33044 B12864.38;34002 B12864.67;34333 B12864.12;39388 B12864.39;39753 B12864.40;40142 B12864.15;40306 B12864.16;29459 B12864.41;30204 B12864.42;34014 B12864.68;34350 B12864.20;37684 B12864.70;37792 B12864.44;40149 B12864.23;40310 B12864.24;41304 B12864.45;41435 B12864.46;41997 B12864.27;42046 B12864.28;42617 B12864.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1518779) 67108864, degreeTerms% "10865 1;10868 -1;26492 -1;27387 -1;29071 -1;29622 -1;29074 -1;29628 -1;31875 -1;32015 -1;37158 -1;37469 -1;37680 -1;37788 -1;39388 -1;39753 -1;40142 -1;40306 -1;37172 -1;37473 -1;39394 -1;39759 -1;37684 -1;37792 -1;40149 -1;40310 -1;42252 -1;42312 -1;42609 -1;42729 -1;42617 -1;42737 -1;42815 -1;42862 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10868 B12864.0;26492 B12864.49;27387 B12864.50;29071 B12864.72;29622 B12864.6;29074 B12864.69;29628 B12864.36;31875 B12864.7;32015 B12864.8;37158 B12864.51;37469 B12864.52;37680 B12864.73;37788 B12864.14;39388 B12864.39;39753 B12864.40;40142 B12864.15;40306 B12864.16;37172 B12864.53;37473 B12864.54;39394 B12864.21;39759 B12864.22;37684 B12864.70;37792 B12864.44;40149 B12864.23;40310 B12864.24;42252 B12864.55;42312 B12864.56;42609 B12864.29;42729 B12864.30;42617 B12864.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1392183) 67108864, degreeTerms% "10865 1;10867 -1;28208 -1;28861 -1;29467 -1;30178 -1;32803 -1;33044 -1;34002 -1;34333 -1;37158 -1;37469 -1;37680 -1;37788 -1;39388 -1;39753 -1;40142 -1;40306 -1;40929 -1;41096 -1;41296 -1;41429 -1;41304 -1;41435 -1;41997 -1;42046 -1;42252 -1;42312 -1;42609 -1;42729 -1;42617 -1;42737 -1;42815 -1;42862 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10867 B12864.0;28208 B12864.57;28861 B12864.58;29467 B12864.9;30178 B12864.10;32803 B12864.37;33044 B12864.38;34002 B12864.67;34333 B12864.12;37158 B12864.51;37469 B12864.52;37680 B12864.73;37788 B12864.14;39388 B12864.39;39753 B12864.40;40142 B12864.15;40306 B12864.16;40929 B12864.59;41096 B12864.60;41296 B12864.25;41429 B12864.26;41304 B12864.45;41435 B12864.46;41997 B12864.27;42046 B12864.28;42252 B12864.55;42312 B12864.56;42609 B12864.29;42729 B12864.30;42617 B12864.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2333709) 67108864, degreeTerms% "10865 1;10866 -1;28231 -1;28894 -1;32819 -1;33059 -1;29459 -1;30204 -1;34014 -1;34350 -1;37172 -1;37473 -1;39394 -1;39759 -1;37684 -1;37792 -1;40149 -1;40310 -1;40929 -1;41096 -1;41296 -1;41429 -1;41304 -1;41435 -1;41997 -1;42046 -1;42252 -1;42312 -1;42609 -1;42729 -1;42617 -1;42737 -1;42815 -1;42862 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10866 B12864.0;28231 B12864.61;28894 B12864.62;32819 B12864.17;33059 B12864.18;29459 B12864.41;30204 B12864.42;34014 B12864.68;34350 B12864.20;37172 B12864.53;37473 B12864.54;39394 B12864.21;39759 B12864.22;37684 B12864.70;37792 B12864.44;40149 B12864.23;40310 B12864.24;40929 B12864.59;41096 B12864.60;41296 B12864.25;41429 B12864.26;41304 B12864.45;41435 B12864.46;41997 B12864.27;42046 B12864.28;42252 B12864.55;42312 B12864.56;42609 B12864.29;42729 B12864.30;42617 B12864.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-481955) 33554432, degreeTerms% "10872 1;10876 -1;18820 -1;20640 -2;21375 -1;27388 -1;29632 -2;32017 -1;28898 -2;30208 -2;33063 -2;34355 -2;37477 -2;37795 -2;39765 -2;40314 -2;41105 -1;41441 -2;42048 -1;42325 -1;42770 -2;42863 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10876 B12864.78;18820 B12864.63;20640 B12864.2;20640 B12864.34;21375 B12864.4;27388 B12864.79;29632 B12864.6;29632 B12864.36;32017 B12864.8;28898 B12864.58;30208 B12864.10;33063 B12864.38;34355 B12864.12;37477 B12864.80;37795 B12864.14;39765 B12864.40;40314 B12864.16;28898 B12864.62;33063 B12864.18;30208 B12864.42;34355 B12864.20;37477 B12864.54;39765 B12864.22;37795 B12864.44;40314 B12864.24;41105 B12864.60;41441 B12864.26;41441 B12864.46;42048 B12864.28;42325 B12864.56;42770 B12864.30;42770 B12864.48;42863 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-628437) 67108864, degreeTerms% "10872 1;10875 -1;19671 -1;20640 -1;21258 -1;21375 -1;29057 -1;29632 -1;31877 -1;32017 -1;29425 -1;30208 -1;33983 -2;34355 -2;37665 -1;37795 -1;40155 -2;40314 -2;32824 -1;33063 -1;39400 -1;39765 -1;41319 -1;41441 -1;42007 -1;42048 -1;42650 -1;42770 -1;42816 -1;42863 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10875 B12864.78;19671 B12864.1;20640 B12864.2;21258 B12864.81;21375 B12864.4;29057 B12864.5;29632 B12864.6;31877 B12864.7;32017 B12864.8;29425 B12864.9;30208 B12864.10;33983 B12864.11;34355 B12864.12;37665 B12864.13;37795 B12864.14;40155 B12864.15;40314 B12864.16;32824 B12864.17;33063 B12864.18;33983 B12864.19;34355 B12864.20;39400 B12864.21;39765 B12864.22;40155 B12864.23;40314 B12864.24;41319 B12864.25;41441 B12864.26;42007 B12864.27;42048 B12864.28;42650 B12864.29;42770 B12864.30;42816 B12864.31;42863 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-628437) 67108864, degreeTerms% "10872 1;10875 -1;19671 -1;20640 -1;21258 -1;21375 -1;29057 -1;29632 -1;31877 -1;32017 -1;32824 -1;33063 -1;33983 -2;34355 -2;39400 -1;39765 -1;40155 -2;40314 -2;29425 -1;30208 -1;37665 -1;37795 -1;41319 -1;41441 -1;42007 -1;42048 -1;42650 -1;42770 -1;42816 -1;42863 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10875 B12864.78;19671 B12864.1;20640 B12864.2;21258 B12864.81;21375 B12864.4;29057 B12864.5;29632 B12864.6;31877 B12864.7;32017 B12864.8;29425 B12864.9;30208 B12864.10;33983 B12864.11;34355 B12864.12;37665 B12864.13;37795 B12864.14;40155 B12864.15;40314 B12864.16;32824 B12864.17;33063 B12864.18;33983 B12864.19;34355 B12864.20;39400 B12864.21;39765 B12864.22;40155 B12864.23;40314 B12864.24;41319 B12864.25;41441 B12864.26;42007 B12864.27;42048 B12864.28;42650 B12864.29;42770 B12864.30;42816 B12864.31;42863 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-450331) 67108864, degreeTerms% "10872 1;10874 -1;26493 -1;27388 -1;29057 -2;29632 -2;31877 -1;32017 -1;37184 -2;37477 -2;37665 -2;37795 -2;39400 -2;39765 -2;40155 -2;40314 -2;42265 -1;42325 -1;42650 -2;42770 -2;42816 -1;42863 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10874 B12864.78;26493 B12864.49;27388 B12864.79;29057 B12864.5;29632 B12864.6;29057 B12864.35;29632 B12864.36;31877 B12864.7;32017 B12864.8;37184 B12864.51;37477 B12864.80;37665 B12864.13;37795 B12864.14;39400 B12864.39;39765 B12864.40;40155 B12864.15;40314 B12864.16;37184 B12864.53;37477 B12864.54;39400 B12864.21;39765 B12864.22;37665 B12864.43;37795 B12864.44;40155 B12864.23;40314 B12864.24;42265 B12864.55;42325 B12864.56;42650 B12864.29;42770 B12864.30;42650 B12864.47;42770 B12864.48;42816 B12864.31;42863 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-564423) 67108864, degreeTerms% "10872 1;10873 -1;28235 -1;28898 -1;29425 -1;30208 -1;32824 -1;33063 -1;33983 -1;34355 -1;37184 -1;37477 -1;37665 -1;37795 -1;39400 -1;39765 -1;40155 -1;40314 -1;40938 -1;41105 -1;41319 -2;41441 -2;42007 -1;42048 -1;42265 -1;42325 -1;42650 -2;42770 -2;42816 -1;42863 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10873 B12864.78;28235 B12864.57;28898 B12864.58;29425 B12864.9;30208 B12864.10;32824 B12864.37;33063 B12864.38;33983 B12864.11;34355 B12864.12;37184 B12864.51;37477 B12864.80;37665 B12864.13;37795 B12864.14;39400 B12864.39;39765 B12864.40;40155 B12864.15;40314 B12864.16;40938 B12864.59;41105 B12864.60;41319 B12864.25;41441 B12864.26;41319 B12864.45;41441 B12864.46;42007 B12864.27;42048 B12864.28;42265 B12864.55;42325 B12864.56;42650 B12864.29;42770 B12864.30;42650 B12864.47;42770 B12864.48;42816 B12864.31;42863 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-564423) 67108864, degreeTerms% "10872 1;10873 -1;28235 -1;28898 -1;32824 -1;33063 -1;29425 -1;30208 -1;33983 -1;34355 -1;37184 -1;37477 -1;39400 -1;39765 -1;37665 -1;37795 -1;40155 -1;40314 -1;40938 -1;41105 -1;41319 -2;41441 -2;42007 -1;42048 -1;42265 -1;42325 -1;42650 -2;42770 -2;42816 -1;42863 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10873 B12864.78;28235 B12864.57;28898 B12864.58;29425 B12864.9;30208 B12864.10;32824 B12864.37;33063 B12864.38;33983 B12864.11;34355 B12864.12;37184 B12864.51;37477 B12864.80;37665 B12864.13;37795 B12864.14;39400 B12864.39;39765 B12864.40;40155 B12864.15;40314 B12864.16;40938 B12864.59;41105 B12864.60;41319 B12864.25;41441 B12864.26;41319 B12864.45;41441 B12864.46;42007 B12864.27;42048 B12864.28;42265 B12864.55;42325 B12864.56;42650 B12864.29;42770 B12864.30;42650 B12864.47;42770 B12864.48;42816 B12864.31;42863 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-117573) 8388608, degreeTerms% "10877 1;10883 -1;18821 -1;20641 -1;20643 -1;21376 -1;27389 -1;29633 -1;29636 -1;32018 -1;28899 -1;30210 -1;33064 -1;34357 -1;37478 -1;37797 -1;39766 -1;40316 -1;28903 -1;33067 -1;30213 -1;34361 -1;37480 -1;39769 -1;37799 -1;40319 -1;41107 -1;41444 -1;41446 -1;42051 -1;42326 -1;42771 -1;42773 -1;42864 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10883 B12864.0;18821 B12864.63;20641 B12864.2;20643 B12864.34;21376 B12864.4;27389 B12864.79;29633 B12864.6;29636 B12864.36;32018 B12864.8;28899 B12864.58;30210 B12864.10;33064 B12864.38;34357 B12864.12;37478 B12864.80;37797 B12864.14;39766 B12864.40;40316 B12864.16;28903 B12864.62;33067 B12864.18;30213 B12864.42;34361 B12864.20;37480 B12864.54;39769 B12864.22;37799 B12864.44;40319 B12864.24;41107 B12864.60;41444 B12864.26;41446 B12864.46;42051 B12864.28;42326 B12864.56;42771 B12864.30;42773 B12864.48;42864 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-720393) 67108864, degreeTerms% "10877 1;10882 -1;19672 -1;20641 -1;21260 -1;21376 -1;29047 -1;29633 -1;31878 -1;32018 -1;29426 -1;30210 -1;33985 -1;34357 -1;37654 -1;37797 -1;40157 -1;40316 -1;32829 -1;33067 -1;33993 -1;34361 -1;39404 -1;39769 -1;40160 -1;40319 -1;41322 -1;41444 -1;42010 -1;42051 -1;42651 -1;42771 -1;42817 -1;42864 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10882 B12864.0;19672 B12864.1;20641 B12864.2;21260 B12864.3;21376 B12864.4;29047 B12864.5;29633 B12864.6;31878 B12864.7;32018 B12864.8;29426 B12864.9;30210 B12864.10;33985 B12864.11;34357 B12864.12;37654 B12864.13;37797 B12864.14;40157 B12864.15;40316 B12864.16;32829 B12864.17;33067 B12864.18;33993 B12864.19;34361 B12864.20;39404 B12864.21;39769 B12864.22;40160 B12864.23;40319 B12864.24;41322 B12864.25;41444 B12864.26;42010 B12864.27;42051 B12864.28;42651 B12864.29;42771 B12864.30;42817 B12864.31;42864 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-109393) 8388608, degreeTerms% "10877 1;10881 -1;19679 -1;20643 -1;21260 -1;21376 -1;29063 -1;29636 -1;31878 -1;32018 -1;32825 -1;33064 -1;33985 -1;34357 -1;39401 -1;39766 -1;40157 -1;40316 -1;29435 -1;30213 -1;33993 -1;34361 -1;37671 -1;37799 -1;40160 -1;40319 -1;41324 -1;41446 -1;42010 -1;42051 -1;42653 -1;42773 -1;42817 -1;42864 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10881 B12864.0;19679 B12864.33;20643 B12864.34;21260 B12864.3;21376 B12864.4;29063 B12864.35;29636 B12864.36;31878 B12864.7;32018 B12864.8;32825 B12864.37;33064 B12864.38;33985 B12864.11;34357 B12864.12;39401 B12864.39;39766 B12864.40;40157 B12864.15;40316 B12864.16;29435 B12864.41;30213 B12864.42;33993 B12864.19;34361 B12864.20;37671 B12864.43;37799 B12864.44;40160 B12864.23;40319 B12864.24;41324 B12864.45;41446 B12864.46;42010 B12864.27;42051 B12864.28;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-442277) 33554432, degreeTerms% "10877 1;10880 -1;26473 -1;27389 -1;29047 -1;29633 -1;29063 -1;29636 -1;31878 -1;32018 -1;37178 -1;37478 -1;37654 -1;37797 -1;39401 -1;39766 -1;40157 -1;40316 -1;37186 -1;37480 -1;39404 -1;39769 -1;37671 -1;37799 -1;40160 -1;40319 -1;42266 -1;42326 -1;42651 -1;42771 -1;42653 -1;42773 -1;42817 -1;42864 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10880 B12864.0;26473 B12864.49;27389 B12864.79;29047 B12864.5;29633 B12864.6;29063 B12864.35;29636 B12864.36;31878 B12864.7;32018 B12864.8;37178 B12864.51;37478 B12864.80;37654 B12864.13;37797 B12864.14;39401 B12864.39;39766 B12864.40;40157 B12864.15;40316 B12864.16;37186 B12864.53;37480 B12864.54;39404 B12864.21;39769 B12864.22;37671 B12864.43;37799 B12864.44;40160 B12864.23;40319 B12864.24;42266 B12864.55;42326 B12864.56;42651 B12864.29;42771 B12864.30;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-611491) 67108864, degreeTerms% "10877 1;10879 -1;28236 -1;28899 -1;29426 -1;30210 -1;32825 -1;33064 -1;33985 -1;34357 -1;37178 -1;37478 -1;37654 -1;37797 -1;39401 -1;39766 -1;40157 -1;40316 -1;40940 -1;41107 -1;41322 -1;41444 -1;41324 -1;41446 -1;42010 -1;42051 -1;42266 -1;42326 -1;42651 -1;42771 -1;42653 -1;42773 -1;42817 -1;42864 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10879 B12864.0;28236 B12864.57;28899 B12864.58;29426 B12864.9;30210 B12864.10;32825 B12864.37;33064 B12864.38;33985 B12864.11;34357 B12864.12;37178 B12864.51;37478 B12864.80;37654 B12864.13;37797 B12864.14;39401 B12864.39;39766 B12864.40;40157 B12864.15;40316 B12864.16;40940 B12864.59;41107 B12864.60;41322 B12864.25;41444 B12864.26;41324 B12864.45;41446 B12864.46;42010 B12864.27;42051 B12864.28;42266 B12864.55;42326 B12864.56;42651 B12864.29;42771 B12864.30;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-420849) 33554432, degreeTerms% "10877 1;10878 -1;28240 -1;28903 -1;32829 -1;33067 -1;29435 -1;30213 -1;33993 -1;34361 -1;37186 -1;37480 -1;39404 -1;39769 -1;37671 -1;37799 -1;40160 -1;40319 -1;40940 -1;41107 -1;41322 -1;41444 -1;41324 -1;41446 -1;42010 -1;42051 -1;42266 -1;42326 -1;42651 -1;42771 -1;42653 -1;42773 -1;42817 -1;42864 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10878 B12864.0;28240 B12864.61;28903 B12864.62;32829 B12864.17;33067 B12864.18;29435 B12864.41;30213 B12864.42;33993 B12864.19;34361 B12864.20;37186 B12864.53;37480 B12864.54;39404 B12864.21;39769 B12864.22;37671 B12864.43;37799 B12864.44;40160 B12864.23;40319 B12864.24;40940 B12864.59;41107 B12864.60;41322 B12864.25;41444 B12864.26;41324 B12864.45;41446 B12864.46;42010 B12864.27;42051 B12864.28;42266 B12864.55;42326 B12864.56;42651 B12864.29;42771 B12864.30;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-592251) 67108864, degreeTerms% "10884 1;10890 -1;18822 -1;20642 -1;20644 -1;21377 -1;27390 -1;29635 -1;29637 -1;32019 -1;28900 -1;30211 -1;33065 -1;34358 -1;37479 -1;37798 -1;39767 -1;40317 -1;28901 -1;33066 -1;30212 -1;34360 -1;37481 -1;39770 -1;37800 -1;40320 -1;41106 -1;41443 -1;41445 -1;42050 -1;42327 -1;42772 -1;42774 -1;42865 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10890 B12864.0;18822 B12864.63;20642 B12864.2;20644 B12864.34;21377 B12864.4;27390 B12864.79;29635 B12864.6;29637 B12864.36;32019 B12864.8;28900 B12864.58;30211 B12864.10;33065 B12864.38;34358 B12864.12;37479 B12864.80;37798 B12864.14;39767 B12864.40;40317 B12864.16;28901 B12864.62;33066 B12864.18;30212 B12864.42;34360 B12864.20;37481 B12864.54;39770 B12864.22;37800 B12864.44;40320 B12864.24;41106 B12864.60;41443 B12864.26;41445 B12864.46;42050 B12864.28;42327 B12864.56;42772 B12864.30;42774 B12864.48;42865 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-645457) 67108864, degreeTerms% "10884 1;10889 -1;19673 -1;20642 -1;21261 -1;21377 -1;29059 -1;29635 -1;31880 -1;32019 -1;29428 -1;30211 -1;33986 -1;34358 -1;37667 -1;37798 -1;40158 -1;40317 -1;32827 -1;33066 -1;33991 -1;34360 -1;39405 -1;39770 -1;40161 -1;40320 -1;41321 -1;41443 -1;42009 -1;42050 -1;42652 -1;42772 -1;42818 -1;42865 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10889 B12864.0;19673 B12864.1;20642 B12864.2;21261 B12864.3;21377 B12864.4;29059 B12864.5;29635 B12864.6;31880 B12864.7;32019 B12864.8;29428 B12864.9;30211 B12864.10;33986 B12864.11;34358 B12864.12;37667 B12864.13;37798 B12864.14;40158 B12864.15;40317 B12864.16;32827 B12864.17;33066 B12864.18;33991 B12864.19;34360 B12864.20;39405 B12864.21;39770 B12864.22;40161 B12864.23;40320 B12864.24;41321 B12864.25;41443 B12864.26;42009 B12864.27;42050 B12864.28;42652 B12864.29;42772 B12864.30;42818 B12864.31;42865 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-515137) 33554432, degreeTerms% "10884 1;10888 -1;19680 -1;20644 -1;21261 -1;21377 -1;29065 -1;29637 -1;31880 -1;32019 -1;32826 -1;33065 -1;33986 -1;34358 -1;39402 -1;39767 -1;40158 -1;40317 -1;29433 -1;30212 -1;33991 -1;34360 -1;37673 -1;37800 -1;40161 -1;40320 -1;41323 -1;41445 -1;42009 -1;42050 -1;42654 -1;42774 -1;42818 -1;42865 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10888 B12864.0;19680 B12864.33;20644 B12864.34;21261 B12864.3;21377 B12864.4;29065 B12864.35;29637 B12864.36;31880 B12864.7;32019 B12864.8;32826 B12864.37;33065 B12864.38;33986 B12864.11;34358 B12864.12;39402 B12864.39;39767 B12864.40;40158 B12864.15;40317 B12864.16;29433 B12864.41;30212 B12864.42;33991 B12864.19;34360 B12864.20;37673 B12864.43;37800 B12864.44;40161 B12864.23;40320 B12864.24;41323 B12864.45;41445 B12864.46;42009 B12864.27;42050 B12864.28;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-631615) 67108864, degreeTerms% "10884 1;10887 -1;26494 -1;27390 -1;29059 -1;29635 -1;29065 -1;29637 -1;31880 -1;32019 -1;37185 -1;37479 -1;37667 -1;37798 -1;39402 -1;39767 -1;40158 -1;40317 -1;37188 -1;37481 -1;39405 -1;39770 -1;37673 -1;37800 -1;40161 -1;40320 -1;42267 -1;42327 -1;42652 -1;42772 -1;42654 -1;42774 -1;42818 -1;42865 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10887 B12864.0;26494 B12864.49;27390 B12864.79;29059 B12864.5;29635 B12864.6;29065 B12864.35;29637 B12864.36;31880 B12864.7;32019 B12864.8;37185 B12864.51;37479 B12864.80;37667 B12864.13;37798 B12864.14;39402 B12864.39;39767 B12864.40;40158 B12864.15;40317 B12864.16;37188 B12864.53;37481 B12864.54;39405 B12864.21;39770 B12864.22;37673 B12864.43;37800 B12864.44;40161 B12864.23;40320 B12864.24;42267 B12864.55;42327 B12864.56;42652 B12864.29;42772 B12864.30;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-364131) 33554432, degreeTerms% "10884 1;10886 -1;28237 -1;28900 -1;29428 -1;30211 -1;32826 -1;33065 -1;33986 -1;34358 -1;37185 -1;37479 -1;37667 -1;37798 -1;39402 -1;39767 -1;40158 -1;40317 -1;40939 -1;41106 -1;41321 -1;41443 -1;41323 -1;41445 -1;42009 -1;42050 -1;42267 -1;42327 -1;42652 -1;42772 -1;42654 -1;42774 -1;42818 -1;42865 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10886 B12864.0;28237 B12864.57;28900 B12864.58;29428 B12864.9;30211 B12864.10;32826 B12864.37;33065 B12864.38;33986 B12864.11;34358 B12864.12;37185 B12864.51;37479 B12864.80;37667 B12864.13;37798 B12864.14;39402 B12864.39;39767 B12864.40;40158 B12864.15;40317 B12864.16;40939 B12864.59;41106 B12864.60;41321 B12864.25;41443 B12864.26;41323 B12864.45;41445 B12864.46;42009 B12864.27;42050 B12864.28;42267 B12864.55;42327 B12864.56;42652 B12864.29;42772 B12864.30;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-566577) 67108864, degreeTerms% "10884 1;10885 -1;28238 -1;28901 -1;32827 -1;33066 -1;29433 -1;30212 -1;33991 -1;34360 -1;37188 -1;37481 -1;39405 -1;39770 -1;37673 -1;37800 -1;40161 -1;40320 -1;40939 -1;41106 -1;41321 -1;41443 -1;41323 -1;41445 -1;42009 -1;42050 -1;42267 -1;42327 -1;42652 -1;42772 -1;42654 -1;42774 -1;42818 -1;42865 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10885 B12864.0;28238 B12864.61;28901 B12864.62;32827 B12864.17;33066 B12864.18;29433 B12864.41;30212 B12864.42;33991 B12864.19;34360 B12864.20;37188 B12864.53;37481 B12864.54;39405 B12864.21;39770 B12864.22;37673 B12864.43;37800 B12864.44;40161 B12864.23;40320 B12864.24;40939 B12864.59;41106 B12864.60;41321 B12864.25;41443 B12864.26;41323 B12864.45;41445 B12864.46;42009 B12864.27;42050 B12864.28;42267 B12864.55;42327 B12864.56;42652 B12864.29;42772 B12864.30;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-27645) 2097152, degreeTerms% "10891 1;10897 -1;18823 -1;20645 -1;20653 -1;21378 -1;27388 -1;29639 -1;29654 -1;32021 -1;28904 -1;30221 -1;33069 -1;34370 -1;37477 -1;37803 -1;39773 -1;40323 -1;28918 -1;33082 -1;30233 -1;34388 -1;37488 -1;39791 -1;37810 -1;40335 -1;41115 -1;41449 -1;41459 -1;42053 -1;42328 -1;42775 -1;42782 -1;42866 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10897 B12864.0;18823 B12864.63;20645 B12864.2;20653 B12864.34;21378 B12864.4;27388 B12864.50;29639 B12864.6;29654 B12864.36;32021 B12864.8;28904 B12864.58;30221 B12864.10;33069 B12864.38;34370 B12864.12;37477 B12864.52;37803 B12864.14;39773 B12864.40;40323 B12864.16;28918 B12864.62;33082 B12864.18;30233 B12864.42;34388 B12864.20;37488 B12864.54;39791 B12864.22;37810 B12864.44;40335 B12864.24;41115 B12864.60;41449 B12864.64;41459 B12864.46;42053 B12864.65;42328 B12864.56;42775 B12864.30;42782 B12864.48;42866 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-286989) 16777216, degreeTerms% "10891 1;10896 -1;19681 -1;20645 -1;21265 -1;21378 -1;29046 -1;29639 -1;31882 -1;32021 -1;29436 -1;30221 -1;34005 -1;34370 -1;37653 -1;37803 -1;40172 -1;40323 -1;32849 -1;33082 -1;34023 -1;34388 -1;39426 -1;39791 -1;40190 -1;40335 -1;41340 -1;41449 -1;42026 -1;42053 -1;42655 -1;42775 -1;42819 -1;42866 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10896 B12864.0;19681 B12864.1;20645 B12864.2;21265 B12864.66;21378 B12864.4;29046 B12864.5;29639 B12864.6;31882 B12864.7;32021 B12864.8;29436 B12864.9;30221 B12864.10;34005 B12864.11;34370 B12864.12;37653 B12864.13;37803 B12864.14;40172 B12864.15;40323 B12864.16;32849 B12864.17;33082 B12864.18;34023 B12864.68;34388 B12864.20;39426 B12864.21;39791 B12864.22;40190 B12864.23;40335 B12864.24;41340 B12864.25;41449 B12864.64;42026 B12864.27;42053 B12864.65;42655 B12864.29;42775 B12864.30;42819 B12864.31;42866 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-656383) 67108864, degreeTerms% "10891 1;10895 -1;19723 -1;20653 -1;21265 -1;21378 -1;29078 -1;29654 -1;31882 -1;32021 -1;32831 -1;33069 -1;34005 -1;34370 -1;39408 -1;39773 -1;40172 -1;40323 -1;29490 -1;30233 -1;34023 -1;34388 -1;37689 -1;37810 -1;40190 -1;40335 -1;41349 -1;41459 -1;42026 -1;42053 -1;42662 -1;42782 -1;42819 -1;42866 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10895 B12864.0;19723 B12864.33;20653 B12864.34;21265 B12864.66;21378 B12864.4;29078 B12864.69;29654 B12864.36;31882 B12864.7;32021 B12864.8;32831 B12864.37;33069 B12864.38;34005 B12864.11;34370 B12864.12;39408 B12864.39;39773 B12864.40;40172 B12864.15;40323 B12864.16;29490 B12864.41;30233 B12864.42;34023 B12864.68;34388 B12864.20;37689 B12864.70;37810 B12864.44;40190 B12864.23;40335 B12864.24;41349 B12864.45;41459 B12864.46;42026 B12864.27;42053 B12864.65;42662 B12864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-238893) 16777216, degreeTerms% "10891 1;10894 -1;26466 -1;27388 -1;29046 -1;29639 -1;29078 -1;29654 -1;31882 -1;32021 -1;37177 -1;37477 -1;37653 -1;37803 -1;39408 -1;39773 -1;40172 -1;40323 -1;37195 -1;37488 -1;39426 -1;39791 -1;37689 -1;37810 -1;40190 -1;40335 -1;42268 -1;42328 -1;42655 -1;42775 -1;42662 -1;42782 -1;42819 -1;42866 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10894 B12864.0;26466 B12864.49;27388 B12864.50;29046 B12864.5;29639 B12864.6;29078 B12864.69;29654 B12864.36;31882 B12864.7;32021 B12864.8;37177 B12864.51;37477 B12864.52;37653 B12864.13;37803 B12864.14;39408 B12864.39;39773 B12864.40;40172 B12864.15;40323 B12864.16;37195 B12864.53;37488 B12864.54;39426 B12864.21;39791 B12864.22;37689 B12864.70;37810 B12864.44;40190 B12864.23;40335 B12864.24;42268 B12864.55;42328 B12864.56;42655 B12864.29;42775 B12864.30;42662 B12864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-151833) 16777216, degreeTerms% "10891 1;10893 -1;28241 -1;28904 -1;29436 -1;30221 -1;32831 -1;33069 -1;34005 -1;34370 -1;37177 -1;37477 -1;37653 -1;37803 -1;39408 -1;39773 -1;40172 -1;40323 -1;40948 -1;41115 -1;41340 -1;41449 -1;41349 -1;41459 -1;42026 -1;42053 -1;42268 -1;42328 -1;42655 -1;42775 -1;42662 -1;42782 -1;42819 -1;42866 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10893 B12864.0;28241 B12864.57;28904 B12864.58;29436 B12864.9;30221 B12864.10;32831 B12864.37;33069 B12864.38;34005 B12864.11;34370 B12864.12;37177 B12864.51;37477 B12864.52;37653 B12864.13;37803 B12864.14;39408 B12864.39;39773 B12864.40;40172 B12864.15;40323 B12864.16;40948 B12864.59;41115 B12864.60;41340 B12864.25;41449 B12864.64;41349 B12864.45;41459 B12864.46;42026 B12864.27;42053 B12864.65;42268 B12864.55;42328 B12864.56;42655 B12864.29;42775 B12864.30;42662 B12864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-100513) 8388608, degreeTerms% "10891 1;10892 -1;28255 -1;28918 -1;32849 -1;33082 -1;29490 -1;30233 -1;34023 -1;34388 -1;37195 -1;37488 -1;39426 -1;39791 -1;37689 -1;37810 -1;40190 -1;40335 -1;40948 -1;41115 -1;41340 -1;41449 -1;41349 -1;41459 -1;42026 -1;42053 -1;42268 -1;42328 -1;42655 -1;42775 -1;42662 -1;42782 -1;42819 -1;42866 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10892 B12864.0;28255 B12864.61;28918 B12864.62;32849 B12864.17;33082 B12864.18;29490 B12864.41;30233 B12864.42;34023 B12864.68;34388 B12864.20;37195 B12864.53;37488 B12864.54;39426 B12864.21;39791 B12864.22;37689 B12864.70;37810 B12864.44;40190 B12864.23;40335 B12864.24;40948 B12864.59;41115 B12864.60;41340 B12864.25;41449 B12864.64;41349 B12864.45;41459 B12864.46;42026 B12864.27;42053 B12864.65;42268 B12864.55;42328 B12864.56;42655 B12864.29;42775 B12864.30;42662 B12864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-373119) 16777216, degreeTerms% "10898 1;10904 -1;18824 -1;20646 -1;20654 -1;21380 -1;27390 -1;29641 -1;29655 -1;32023 -1;28905 -1;30222 -1;33070 -1;34371 -1;37479 -1;37804 -1;39774 -1;40324 -1;28915 -1;33080 -1;30231 -1;34386 -1;37489 -1;39792 -1;37811 -1;40336 -1;41110 -1;41450 -1;41456 -1;42054 -1;42329 -1;42776 -1;42783 -1;42867 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10904 B12864.0;18824 B12864.63;20646 B12864.2;20654 B12864.34;21380 B12864.4;27390 B12864.50;29641 B12864.6;29655 B12864.36;32023 B12864.8;28905 B12864.58;30222 B12864.10;33070 B12864.38;34371 B12864.12;37479 B12864.52;37804 B12864.14;39774 B12864.40;40324 B12864.16;28915 B12864.62;33080 B12864.18;30231 B12864.42;34386 B12864.20;37489 B12864.54;39792 B12864.22;37811 B12864.44;40336 B12864.24;41110 B12864.60;41450 B12864.26;41456 B12864.46;42054 B12864.28;42329 B12864.56;42776 B12864.30;42783 B12864.48;42867 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-120031) 4194304, degreeTerms% "10898 1;10903 -1;19682 -1;20646 -1;21266 -1;21380 -1;29049 -1;29641 -1;31884 -1;32023 -1;29438 -1;30222 -1;34006 -1;34371 -1;37656 -1;37804 -1;40173 -1;40324 -1;32844 -1;33080 -1;34021 -1;34386 -1;39427 -1;39792 -1;40191 -1;40336 -1;41335 -1;41450 -1;42021 -1;42054 -1;42656 -1;42776 -1;42820 -1;42867 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10903 B12864.0;19682 B12864.1;20646 B12864.2;21266 B12864.3;21380 B12864.4;29049 B12864.5;29641 B12864.6;31884 B12864.7;32023 B12864.8;29438 B12864.9;30222 B12864.10;34006 B12864.11;34371 B12864.12;37656 B12864.13;37804 B12864.14;40173 B12864.15;40324 B12864.16;32844 B12864.17;33080 B12864.18;34021 B12864.19;34386 B12864.20;39427 B12864.21;39792 B12864.22;40191 B12864.23;40336 B12864.24;41335 B12864.25;41450 B12864.26;42021 B12864.27;42054 B12864.28;42656 B12864.29;42776 B12864.30;42820 B12864.31;42867 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1502065) 67108864, degreeTerms% "10898 1;10902 -1;19724 -1;20654 -1;21266 -1;21380 -1;29079 -1;29655 -1;31884 -1;32023 -1;32832 -1;33070 -1;34006 -1;34371 -1;39409 -1;39774 -1;40173 -1;40324 -1;29487 -1;30231 -1;34021 -1;34386 -1;37690 -1;37811 -1;40191 -1;40336 -1;41346 -1;41456 -1;42021 -1;42054 -1;42663 -1;42783 -1;42820 -1;42867 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10902 B12864.0;19724 B12864.33;20654 B12864.34;21266 B12864.3;21380 B12864.4;29079 B12864.69;29655 B12864.36;31884 B12864.7;32023 B12864.8;32832 B12864.37;33070 B12864.38;34006 B12864.11;34371 B12864.12;39409 B12864.39;39774 B12864.40;40173 B12864.15;40324 B12864.16;29487 B12864.41;30231 B12864.42;34021 B12864.19;34386 B12864.20;37690 B12864.70;37811 B12864.44;40191 B12864.23;40336 B12864.24;41346 B12864.45;41456 B12864.46;42021 B12864.27;42054 B12864.28;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1006603) 33554432, degreeTerms% "10898 1;10901 -1;26474 -1;27390 -1;29049 -1;29641 -1;29079 -1;29655 -1;31884 -1;32023 -1;37179 -1;37479 -1;37656 -1;37804 -1;39409 -1;39774 -1;40173 -1;40324 -1;37197 -1;37489 -1;39427 -1;39792 -1;37690 -1;37811 -1;40191 -1;40336 -1;42269 -1;42329 -1;42656 -1;42776 -1;42663 -1;42783 -1;42820 -1;42867 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10901 B12864.0;26474 B12864.49;27390 B12864.50;29049 B12864.5;29641 B12864.6;29079 B12864.69;29655 B12864.36;31884 B12864.7;32023 B12864.8;37179 B12864.51;37479 B12864.52;37656 B12864.13;37804 B12864.14;39409 B12864.39;39774 B12864.40;40173 B12864.15;40324 B12864.16;37197 B12864.53;37489 B12864.54;39427 B12864.21;39792 B12864.22;37690 B12864.70;37811 B12864.44;40191 B12864.23;40336 B12864.24;42269 B12864.55;42329 B12864.56;42656 B12864.29;42776 B12864.30;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-328433) 8388608, degreeTerms% "10898 1;10900 -1;28242 -1;28905 -1;29438 -1;30222 -1;32832 -1;33070 -1;34006 -1;34371 -1;37179 -1;37479 -1;37656 -1;37804 -1;39409 -1;39774 -1;40173 -1;40324 -1;40943 -1;41110 -1;41335 -1;41450 -1;41346 -1;41456 -1;42021 -1;42054 -1;42269 -1;42329 -1;42656 -1;42776 -1;42663 -1;42783 -1;42820 -1;42867 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10900 B12864.0;28242 B12864.57;28905 B12864.58;29438 B12864.9;30222 B12864.10;32832 B12864.37;33070 B12864.38;34006 B12864.11;34371 B12864.12;37179 B12864.51;37479 B12864.52;37656 B12864.13;37804 B12864.14;39409 B12864.39;39774 B12864.40;40173 B12864.15;40324 B12864.16;40943 B12864.59;41110 B12864.60;41335 B12864.25;41450 B12864.26;41346 B12864.45;41456 B12864.46;42021 B12864.27;42054 B12864.28;42269 B12864.55;42329 B12864.56;42656 B12864.29;42776 B12864.30;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-480563) 16777216, degreeTerms% "10898 1;10899 -1;28252 -1;28915 -1;32844 -1;33080 -1;29487 -1;30231 -1;34021 -1;34386 -1;37197 -1;37489 -1;39427 -1;39792 -1;37690 -1;37811 -1;40191 -1;40336 -1;40943 -1;41110 -1;41335 -1;41450 -1;41346 -1;41456 -1;42021 -1;42054 -1;42269 -1;42329 -1;42656 -1;42776 -1;42663 -1;42783 -1;42820 -1;42867 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10899 B12864.0;28252 B12864.61;28915 B12864.62;32844 B12864.17;33080 B12864.18;29487 B12864.41;30231 B12864.42;34021 B12864.19;34386 B12864.20;37197 B12864.53;37489 B12864.54;39427 B12864.21;39792 B12864.22;37690 B12864.70;37811 B12864.44;40191 B12864.23;40336 B12864.24;40943 B12864.59;41110 B12864.60;41335 B12864.25;41450 B12864.26;41346 B12864.45;41456 B12864.46;42021 B12864.27;42054 B12864.28;42269 B12864.55;42329 B12864.56;42656 B12864.29;42776 B12864.30;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-302661) 33554432, degreeTerms% "10905 1;10909 -1;18825 -1;20647 -2;21381 -1;27389 -1;29642 -2;32024 -1;28908 -2;30224 -2;33072 -2;34374 -2;37480 -2;37805 -2;39776 -2;40326 -2;41116 -1;41454 -2;42057 -1;42330 -1;42777 -2;42868 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10909 B12864.78;18825 B12864.63;20647 B12864.2;20647 B12864.34;21381 B12864.4;27389 B12864.74;29642 B12864.6;29642 B12864.36;32024 B12864.8;28908 B12864.58;30224 B12864.10;33072 B12864.38;34374 B12864.12;37480 B12864.52;37805 B12864.14;39776 B12864.40;40326 B12864.16;28908 B12864.62;33072 B12864.18;30224 B12864.42;34374 B12864.20;37480 B12864.75;39776 B12864.22;37805 B12864.44;40326 B12864.24;41116 B12864.60;41454 B12864.64;41454 B12864.82;42057 B12864.65;42330 B12864.56;42777 B12864.30;42777 B12864.48;42868 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-21413) 8388608, degreeTerms% "10905 1;10908 -1;19688 -1;20647 -1;21267 -1;21381 -1;29054 -1;29642 -1;31885 -1;32024 -1;29445 -1;30224 -1;34011 -2;34374 -2;37661 -1;37805 -1;40175 -2;40326 -2;32835 -1;33072 -1;39411 -1;39776 -1;41342 -1;41454 -1;42027 -1;42057 -1;42657 -1;42777 -1;42821 -1;42868 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10908 B12864.78;19688 B12864.1;20647 B12864.2;21267 B12864.81;21381 B12864.4;29054 B12864.5;29642 B12864.6;31885 B12864.7;32024 B12864.8;29445 B12864.9;30224 B12864.10;34011 B12864.11;34374 B12864.12;37661 B12864.13;37805 B12864.14;40175 B12864.15;40326 B12864.16;32835 B12864.17;33072 B12864.18;34011 B12864.19;34374 B12864.20;39411 B12864.21;39776 B12864.22;40175 B12864.23;40326 B12864.24;41342 B12864.25;41454 B12864.64;42027 B12864.27;42057 B12864.65;42657 B12864.29;42777 B12864.30;42821 B12864.31;42868 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-21413) 8388608, degreeTerms% "10905 1;10908 -1;19688 -1;20647 -1;21267 -1;21381 -1;29054 -1;29642 -1;31885 -1;32024 -1;32835 -1;33072 -1;34011 -2;34374 -2;39411 -1;39776 -1;40175 -2;40326 -2;29445 -1;30224 -1;37661 -1;37805 -1;41342 -1;41454 -1;42027 -1;42057 -1;42657 -1;42777 -1;42821 -1;42868 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10908 B12864.78;19688 B12864.1;20647 B12864.2;21267 B12864.81;21381 B12864.4;29054 B12864.5;29642 B12864.6;31885 B12864.7;32024 B12864.8;29445 B12864.9;30224 B12864.10;34011 B12864.11;34374 B12864.12;37661 B12864.13;37805 B12864.14;40175 B12864.15;40326 B12864.16;32835 B12864.17;33072 B12864.18;34011 B12864.19;34374 B12864.20;39411 B12864.21;39776 B12864.22;40175 B12864.23;40326 B12864.24;41342 B12864.25;41454 B12864.64;42027 B12864.27;42057 B12864.65;42657 B12864.29;42777 B12864.30;42821 B12864.31;42868 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-386769) 33554432, degreeTerms% "10905 1;10907 -1;26467 -1;27389 -1;29054 -2;29642 -2;31885 -1;32024 -1;37180 -2;37480 -2;37661 -2;37805 -2;39411 -2;39776 -2;40175 -2;40326 -2;42270 -1;42330 -1;42657 -2;42777 -2;42821 -1;42868 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10907 B12864.78;26467 B12864.49;27389 B12864.74;29054 B12864.5;29642 B12864.6;29054 B12864.35;29642 B12864.36;31885 B12864.7;32024 B12864.8;37180 B12864.51;37480 B12864.52;37661 B12864.13;37805 B12864.14;39411 B12864.39;39776 B12864.40;40175 B12864.15;40326 B12864.16;37180 B12864.53;37480 B12864.75;39411 B12864.21;39776 B12864.22;37661 B12864.43;37805 B12864.44;40175 B12864.23;40326 B12864.24;42270 B12864.55;42330 B12864.56;42657 B12864.29;42777 B12864.30;42657 B12864.47;42777 B12864.48;42821 B12864.31;42868 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-563479) 67108864, degreeTerms% "10905 1;10906 -1;28245 -1;28908 -1;29445 -1;30224 -1;32835 -1;33072 -1;34011 -1;34374 -1;37180 -1;37480 -1;37661 -1;37805 -1;39411 -1;39776 -1;40175 -1;40326 -1;40949 -1;41116 -1;41342 -2;41454 -2;42027 -1;42057 -1;42270 -1;42330 -1;42657 -2;42777 -2;42821 -1;42868 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10906 B12864.78;28245 B12864.57;28908 B12864.58;29445 B12864.9;30224 B12864.10;32835 B12864.37;33072 B12864.38;34011 B12864.11;34374 B12864.12;37180 B12864.51;37480 B12864.52;37661 B12864.13;37805 B12864.14;39411 B12864.39;39776 B12864.40;40175 B12864.15;40326 B12864.16;40949 B12864.59;41116 B12864.60;41342 B12864.25;41454 B12864.64;41342 B12864.45;41454 B12864.82;42027 B12864.27;42057 B12864.65;42270 B12864.55;42330 B12864.56;42657 B12864.29;42777 B12864.30;42657 B12864.47;42777 B12864.48;42821 B12864.31;42868 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12912
end
