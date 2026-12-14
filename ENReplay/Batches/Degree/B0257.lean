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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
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
namespace EN.Certificate.ReplayDegreeRows.Rows16448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1072445) 67108864, degreeTerms% "14241 1;14243 -1;30820 -1;31616 -1;31939 -1;34569 -1;38766 -1;39765 -1;40109 -1;40807 -1;38790 -1;39773 -1;40122 -1;40813 -1;44267 -1;44553 -1;44642 -1;44747 -1;44396 -1;45713 -1;45860 -1;46016 -1;46472 -1;46549 -1;46735 -1;46831 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47035 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14243 B16320.0;30820 B16320.49;31616 B16320.50;31939 B16320.51;34569 B16320.52;38766 B16320.73;39765 B16320.10;40109 B16320.11;40807 B16320.12;38790 B16320.37;39773 B16320.38;40122 B16320.39;40813 B16320.40;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B16320.16;44396 B16320.53;45713 B16320.54;45860 B16320.55;46016 B16320.56;46472 B16320.74;46549 B16320.26;46735 B16320.27;46831 B16320.28;46499 B16320.45;46558 B16320.69;46744 B16320.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1330645) 67108864, degreeTerms% "14241 1;14242 -1;37918 -1;38716 -1;43991 -1;45052 -1;39630 -1;41805 -1;45369 -1;45609 -1;39693 -1;41823 -1;45396 -1;45613 -1;42412 -1;43054 -1;46305 -1;46356 -1;44396 -1;45713 -1;45860 -1;46016 -1;46472 -1;46549 -1;46735 -1;46831 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47035 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14242 B16320.0;37918 B16320.57;38716 B16320.58;43991 B16320.59;45052 B16320.60;39630 B16320.17;41805 B16320.18;45369 B16320.72;45609 B16320.83;39693 B16320.41;41823 B16320.42;45396 B16320.43;45613 B16320.84;42412 B16320.21;43054 B16320.22;46305 B16320.23;46356 B16320.24;44396 B16320.53;45713 B16320.54;45860 B16320.55;46016 B16320.56;46472 B16320.74;46549 B16320.26;46735 B16320.27;46831 B16320.28;46499 B16320.45;46558 B16320.69;46744 B16320.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1947467) 67108864, degreeTerms% "14248 1;14253 -1;23157 -1;24085 -1;29636 -2;34356 -2;36131 -1;40315 -1;31617 -1;34570 -1;39766 -2;40808 -2;44554 -1;44748 -1;38718 -1;45053 -1;41808 -2;45610 -2;43057 -1;46357 -1;45714 -1;46017 -1;46550 -2;46832 -2;47036 -1;47151 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14253 B16320.0;23157 B16320.61;24085 B16320.62;29636 B16320.2;34356 B16320.4;29636 B16320.34;34356 B16320.36;36131 B16320.6;40315 B16320.8;31617 B16320.50;34570 B16320.52;39766 B16320.10;40808 B16320.12;39766 B16320.38;40808 B16320.40;44554 B16320.14;44748 B16320.16;38718 B16320.58;45053 B16320.60;41808 B16320.18;45610 B16320.83;41808 B16320.42;45610 B16320.84;43057 B16320.22;46357 B16320.85;45714 B16320.54;46017 B16320.56;46550 B16320.26;46832 B16320.28;46550 B16320.69;46832 B16320.70;47036 B16320.30;47151 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-678289) 33554432, degreeTerms% "14248 1;14252 -1;23380 -1;24085 -1;31849 -2;34356 -2;39862 -1;40315 -1;31940 -1;34570 -1;40110 -2;40808 -2;44643 -1;44748 -1;43992 -1;45053 -1;45375 -2;45610 -2;46308 -1;46357 -1;45861 -1;46017 -1;46736 -2;46832 -2;47089 -1;47151 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14252 B16320.0;23380 B16320.65;24085 B16320.62;31849 B16320.71;34356 B16320.4;31849 B16320.76;34356 B16320.36;39862 B16320.86;40315 B16320.8;31940 B16320.51;34570 B16320.52;40110 B16320.11;40808 B16320.12;40110 B16320.39;40808 B16320.40;44643 B16320.87;44748 B16320.16;43992 B16320.59;45053 B16320.60;45375 B16320.72;45610 B16320.83;45375 B16320.88;45610 B16320.84;46308 B16320.23;46357 B16320.85;45861 B16320.55;46017 B16320.56;46736 B16320.27;46832 B16320.28;46736 B16320.47;46832 B16320.70;47089 B16320.31;47151 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-873807) 33554432, degreeTerms% "14248 1;14251 -1;26925 -1;29636 -1;31849 -1;34356 -1;33901 -1;36131 -1;39862 -1;40315 -1;38774 -1;39766 -1;40110 -1;40808 -1;44268 -1;44554 -1;44643 -1;44748 -1;39639 -1;41808 -1;45375 -1;45610 -1;42415 -1;43057 -1;46308 -1;46357 -1;46482 -1;46550 -1;46736 -1;46832 -1;46948 -1;47036 -1;47089 -1;47151 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14251 B16320.66;26925 B16320.1;29636 B16320.2;31849 B16320.71;34356 B16320.4;33901 B16320.5;36131 B16320.6;39862 B16320.86;40315 B16320.8;38774 B16320.73;39766 B16320.10;40110 B16320.11;40808 B16320.12;44268 B16320.13;44554 B16320.14;44643 B16320.87;44748 B16320.16;39639 B16320.17;41808 B16320.18;45375 B16320.72;45610 B16320.83;42415 B16320.21;43057 B16320.22;46308 B16320.23;46357 B16320.85;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-873807) 33554432, degreeTerms% "14248 1;14251 -1;26925 -1;29636 -1;31849 -1;34356 -1;33901 -1;36131 -1;39862 -1;40315 -1;38774 -1;39766 -1;40110 -1;40808 -1;44268 -1;44554 -1;44643 -1;44748 -1;39639 -1;41808 -1;45375 -1;45610 -1;42415 -1;43057 -1;46308 -1;46357 -1;46482 -1;46550 -1;46736 -1;46832 -1;46948 -1;47036 -1;47089 -1;47151 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6375) 262144, degreeTerms% "14248 1;14250 -1;30821 -1;31617 -1;31940 -1;34570 -1;38774 -2;39766 -2;40110 -2;40808 -2;44268 -1;44554 -1;44643 -1;44748 -1;44397 -1;45714 -1;45861 -1;46017 -1;46482 -2;46550 -2;46736 -2;46832 -2;46948 -1;47036 -1;47089 -1;47151 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14250 B16320.0;30821 B16320.49;31617 B16320.50;31940 B16320.51;34570 B16320.52;38774 B16320.73;39766 B16320.10;40110 B16320.11;40808 B16320.12;38774 B16320.79;39766 B16320.38;40110 B16320.39;40808 B16320.40;44268 B16320.13;44554 B16320.14;44643 B16320.87;44748 B16320.16;44397 B16320.53;45714 B16320.54;45861 B16320.55;46017 B16320.56;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46482 B16320.80;46550 B16320.69;46736 B16320.47;46832 B16320.70;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1494107) 67108864, degreeTerms% "14248 1;14249 -1;37920 -1;38718 -1;43992 -1;45053 -1;39639 -2;41808 -2;45375 -2;45610 -2;42415 -1;43057 -1;46308 -1;46357 -1;44397 -1;45714 -1;45861 -1;46017 -1;46482 -2;46550 -2;46736 -2;46832 -2;46948 -1;47036 -1;47089 -1;47151 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14249 B16320.0;37920 B16320.57;38718 B16320.58;43992 B16320.59;45053 B16320.60;39639 B16320.17;41808 B16320.18;45375 B16320.72;45610 B16320.83;39639 B16320.41;41808 B16320.42;45375 B16320.88;45610 B16320.84;42415 B16320.21;43057 B16320.22;46308 B16320.23;46357 B16320.85;44397 B16320.53;45714 B16320.54;45861 B16320.55;46017 B16320.56;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46482 B16320.80;46550 B16320.69;46736 B16320.47;46832 B16320.70;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-511575) 33554432, degreeTerms% "14254 1;14260 -1;23158 -1;24086 -1;29637 -1;34358 -1;29655 -1;34365 -1;36133 -1;40317 -1;31618 -1;34572 -1;39767 -1;40809 -1;39774 -1;40815 -1;44555 -1;44749 -1;38707 -1;45047 -1;41810 -1;45611 -1;41825 -1;45614 -1;43060 -1;46358 -1;45715 -1;46018 -1;46551 -1;46833 -1;46559 -1;46841 -1;47037 -1;47152 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14260 B16320.0;23158 B16320.61;24086 B16320.62;29637 B16320.2;34358 B16320.4;29655 B16320.34;34365 B16320.36;36133 B16320.6;40317 B16320.8;31618 B16320.50;34572 B16320.52;39767 B16320.10;40809 B16320.12;39774 B16320.38;40815 B16320.40;44555 B16320.14;44749 B16320.16;38707 B16320.58;45047 B16320.60;41810 B16320.18;45611 B16320.83;41825 B16320.42;45614 B16320.84;43060 B16320.22;46358 B16320.85;45715 B16320.54;46018 B16320.56;46551 B16320.26;46833 B16320.28;46559 B16320.69;46841 B16320.70;47037 B16320.30;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-779041) 67108864, degreeTerms% "14254 1;14259 -1;23381 -1;24086 -1;31850 -1;34358 -1;31861 -1;34365 -1;39864 -1;40317 -1;31942 -1;34572 -1;40112 -1;40809 -1;40124 -1;40815 -1;44645 -1;44749 -1;43974 -1;45047 -1;45377 -1;45611 -1;45398 -1;45614 -1;46312 -1;46358 -1;45862 -1;46018 -1;46737 -1;46833 -1;46745 -1;46841 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14259 B16320.0;23381 B16320.65;24086 B16320.62;31850 B16320.71;34358 B16320.4;31861 B16320.76;34365 B16320.36;39864 B16320.86;40317 B16320.8;31942 B16320.51;34572 B16320.52;40112 B16320.11;40809 B16320.12;40124 B16320.39;40815 B16320.40;44645 B16320.87;44749 B16320.16;43974 B16320.59;45047 B16320.60;45377 B16320.72;45611 B16320.83;45398 B16320.88;45614 B16320.84;46312 B16320.23;46358 B16320.85;45862 B16320.55;46018 B16320.56;46737 B16320.27;46833 B16320.28;46745 B16320.47;46841 B16320.70;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-367979) 33554432, degreeTerms% "14254 1;14258 -1;26926 -1;29637 -1;31850 -1;34358 -1;33907 -1;36133 -1;39864 -1;40317 -1;38775 -1;39767 -1;40112 -1;40809 -1;44269 -1;44555 -1;44645 -1;44749 -1;39634 -1;41810 -1;45377 -1;45611 -1;42421 -1;43060 -1;46312 -1;46358 -1;46479 -1;46551 -1;46737 -1;46833 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14258 B16320.0;26926 B16320.1;29637 B16320.2;31850 B16320.71;34358 B16320.4;33907 B16320.5;36133 B16320.6;39864 B16320.86;40317 B16320.8;38775 B16320.73;39767 B16320.10;40112 B16320.11;40809 B16320.12;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;39634 B16320.17;41810 B16320.18;45377 B16320.72;45611 B16320.83;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B16320.85;46479 B16320.74;46551 B16320.26;46737 B16320.27;46833 B16320.28;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-276045) 33554432, degreeTerms% "14254 1;14257 -1;26978 -1;29655 -1;31861 -1;34365 -1;33907 -1;36133 -1;39864 -1;40317 -1;38791 -1;39774 -1;40124 -1;40815 -1;44269 -1;44555 -1;44645 -1;44749 -1;39673 -1;41825 -1;45398 -1;45614 -1;42421 -1;43060 -1;46312 -1;46358 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14257 B16320.0;26978 B16320.33;29655 B16320.34;31861 B16320.76;34365 B16320.36;33907 B16320.5;36133 B16320.6;39864 B16320.86;40317 B16320.8;38791 B16320.37;39774 B16320.38;40124 B16320.39;40815 B16320.40;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;39673 B16320.41;41825 B16320.42;45398 B16320.88;45614 B16320.84;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B16320.85;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1050655) 67108864, degreeTerms% "14254 1;14256 -1;30822 -1;31618 -1;31942 -1;34572 -1;38775 -1;39767 -1;40112 -1;40809 -1;38791 -1;39774 -1;40124 -1;40815 -1;44269 -1;44555 -1;44645 -1;44749 -1;44380 -1;45715 -1;45862 -1;46018 -1;46479 -1;46551 -1;46737 -1;46833 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14256 B16320.0;30822 B16320.49;31618 B16320.50;31942 B16320.51;34572 B16320.52;38775 B16320.73;39767 B16320.10;40112 B16320.11;40809 B16320.12;38791 B16320.37;39774 B16320.38;40124 B16320.39;40815 B16320.40;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;44380 B16320.53;45715 B16320.54;45862 B16320.55;46018 B16320.56;46479 B16320.74;46551 B16320.26;46737 B16320.27;46833 B16320.28;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-115155) 8388608, degreeTerms% "14254 1;14255 -1;37888 -1;38707 -1;43974 -1;45047 -1;39634 -1;41810 -1;45377 -1;45611 -1;39673 -1;41825 -1;45398 -1;45614 -1;42421 -1;43060 -1;46312 -1;46358 -1;44380 -1;45715 -1;45862 -1;46018 -1;46479 -1;46551 -1;46737 -1;46833 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14255 B16320.0;37888 B16320.57;38707 B16320.58;43974 B16320.59;45047 B16320.60;39634 B16320.17;41810 B16320.18;45377 B16320.72;45611 B16320.83;39673 B16320.41;41825 B16320.42;45398 B16320.88;45614 B16320.84;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B16320.85;44380 B16320.53;45715 B16320.54;45862 B16320.55;46018 B16320.56;46479 B16320.74;46551 B16320.26;46737 B16320.27;46833 B16320.28;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1418589) 67108864, degreeTerms% "14261 1;14267 -1;23159 -1;24087 -1;29633 -1;34359 -1;29642 -1;34366 -1;36126 -1;40318 -1;31622 -1;34576 -1;39769 -1;40811 -1;39776 -1;40817 -1;44556 -1;44750 -1;38714 -1;45055 -1;41798 -1;45601 -1;41801 -1;45604 -1;43051 -1;46352 -1;45720 -1;46023 -1;46556 -1;46838 -1;46563 -1;46845 -1;47038 -1;47153 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14267 B16320.0;23159 B16320.61;24087 B16320.62;29633 B16320.2;34359 B16320.4;29642 B16320.34;34366 B16320.36;36126 B16320.6;40318 B16320.8;31622 B16320.50;34576 B16320.52;39769 B16320.10;40811 B16320.12;39776 B16320.38;40817 B16320.40;44556 B16320.14;44750 B16320.16;38714 B16320.58;45055 B16320.60;41798 B16320.18;45601 B16320.20;41801 B16320.42;45604 B16320.44;43051 B16320.22;46352 B16320.24;45720 B16320.54;46023 B16320.56;46556 B16320.26;46838 B16320.28;46563 B16320.69;46845 B16320.70;47038 B16320.30;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1347563) 67108864, degreeTerms% "14261 1;14266 -1;23387 -1;24087 -1;31853 -1;34359 -1;31863 -1;34366 -1;39869 -1;40318 -1;31950 -1;34576 -1;40118 -1;40811 -1;40130 -1;40817 -1;44650 -1;44750 -1;43999 -1;45055 -1;45357 -1;45601 -1;45364 -1;45604 -1;46299 -1;46352 -1;45867 -1;46023 -1;46742 -1;46838 -1;46750 -1;46845 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14266 B16320.0;23387 B16320.65;24087 B16320.62;31853 B16320.71;34359 B16320.4;31863 B16320.76;34366 B16320.36;39869 B16320.86;40318 B16320.8;31950 B16320.51;34576 B16320.52;40118 B16320.11;40811 B16320.12;40130 B16320.39;40817 B16320.40;44650 B16320.87;44750 B16320.16;43999 B16320.59;45055 B16320.60;45357 B16320.72;45601 B16320.20;45364 B16320.88;45604 B16320.44;46299 B16320.23;46352 B16320.24;45867 B16320.55;46023 B16320.56;46742 B16320.27;46838 B16320.28;46750 B16320.47;46845 B16320.70;47091 B16320.31;47153 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-790491) 33554432, degreeTerms% "14261 1;14265 -1;26918 -1;29633 -1;31853 -1;34359 -1;33879 -1;36126 -1;39869 -1;40318 -1;38767 -1;39769 -1;40118 -1;40811 -1;44270 -1;44556 -1;44650 -1;44750 -1;39619 -1;41798 -1;45357 -1;45601 -1;42391 -1;43051 -1;46299 -1;46352 -1;46473 -1;46556 -1;46742 -1;46838 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14265 B16320.0;26918 B16320.1;29633 B16320.2;31853 B16320.71;34359 B16320.4;33879 B16320.5;36126 B16320.6;39869 B16320.86;40318 B16320.8;38767 B16320.73;39769 B16320.10;40118 B16320.11;40811 B16320.12;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;39619 B16320.17;41798 B16320.18;45357 B16320.72;45601 B16320.20;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B16320.24;46473 B16320.74;46556 B16320.26;46742 B16320.27;46838 B16320.28;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1316161) 67108864, degreeTerms% "14261 1;14264 -1;26935 -1;29642 -1;31863 -1;34366 -1;33879 -1;36126 -1;39869 -1;40318 -1;38782 -1;39776 -1;40130 -1;40817 -1;44270 -1;44556 -1;44650 -1;44750 -1;39628 -1;41801 -1;45364 -1;45604 -1;42391 -1;43051 -1;46299 -1;46352 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14264 B16320.0;26935 B16320.33;29642 B16320.34;31863 B16320.76;34366 B16320.36;33879 B16320.5;36126 B16320.6;39869 B16320.86;40318 B16320.8;38782 B16320.79;39776 B16320.38;40130 B16320.39;40817 B16320.40;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;39628 B16320.41;41801 B16320.42;45364 B16320.88;45604 B16320.44;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B16320.24;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1441305) 67108864, degreeTerms% "14261 1;14263 -1;30823 -1;31622 -1;31950 -1;34576 -1;38767 -1;39769 -1;40118 -1;40811 -1;38782 -1;39776 -1;40130 -1;40817 -1;44270 -1;44556 -1;44650 -1;44750 -1;44398 -1;45720 -1;45867 -1;46023 -1;46473 -1;46556 -1;46742 -1;46838 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14263 B16320.0;30823 B16320.49;31622 B16320.50;31950 B16320.51;34576 B16320.52;38767 B16320.73;39769 B16320.10;40118 B16320.11;40811 B16320.12;38782 B16320.79;39776 B16320.38;40130 B16320.39;40817 B16320.40;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;44398 B16320.53;45720 B16320.54;45867 B16320.55;46023 B16320.56;46473 B16320.74;46556 B16320.26;46742 B16320.27;46838 B16320.28;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1123675) 67108864, degreeTerms% "14261 1;14262 -1;37916 -1;38714 -1;43999 -1;45055 -1;39619 -1;41798 -1;45357 -1;45601 -1;39628 -1;41801 -1;45364 -1;45604 -1;42391 -1;43051 -1;46299 -1;46352 -1;44398 -1;45720 -1;45867 -1;46023 -1;46473 -1;46556 -1;46742 -1;46838 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14262 B16320.0;37916 B16320.57;38714 B16320.58;43999 B16320.59;45055 B16320.60;39619 B16320.17;41798 B16320.18;45357 B16320.72;45601 B16320.20;39628 B16320.41;41801 B16320.42;45364 B16320.88;45604 B16320.44;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B16320.24;44398 B16320.53;45720 B16320.54;45867 B16320.55;46023 B16320.56;46473 B16320.74;46556 B16320.26;46742 B16320.27;46838 B16320.28;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-263117) 33554432, degreeTerms% "14268 1;14274 -1;23160 -1;24088 -1;29634 -1;34360 -1;29656 -1;34369 -1;36130 -1;40320 -1;31619 -1;34573 -1;39768 -1;40810 -1;39778 -1;40819 -1;44557 -1;44751 -1;38717 -1;45056 -1;41807 -1;45611 -1;41824 -1;45618 -1;43056 -1;46358 -1;45718 -1;46021 -1;46555 -1;46837 -1;46564 -1;46846 -1;47039 -1;47154 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14274 B16320.0;23160 B16320.61;24088 B16320.62;29634 B16320.2;34360 B16320.4;29656 B16320.34;34369 B16320.36;36130 B16320.6;40320 B16320.8;31619 B16320.50;34573 B16320.52;39768 B16320.10;40810 B16320.12;39778 B16320.38;40819 B16320.40;44557 B16320.14;44751 B16320.16;38717 B16320.58;45056 B16320.60;41807 B16320.18;45611 B16320.20;41824 B16320.42;45618 B16320.84;43056 B16320.22;46358 B16320.24;45718 B16320.54;46021 B16320.56;46555 B16320.26;46837 B16320.28;46564 B16320.69;46846 B16320.70;47039 B16320.30;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-559487) 67108864, degreeTerms% "14268 1;14273 -1;23388 -1;24088 -1;31854 -1;34360 -1;31866 -1;34369 -1;39870 -1;40320 -1;31947 -1;34573 -1;40117 -1;40810 -1;40132 -1;40819 -1;44651 -1;44751 -1;44000 -1;45056 -1;45371 -1;45611 -1;45397 -1;45618 -1;46307 -1;46358 -1;45865 -1;46021 -1;46741 -1;46837 -1;46751 -1;46846 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14273 B16320.0;23388 B16320.65;24088 B16320.62;31854 B16320.71;34360 B16320.4;31866 B16320.35;34369 B16320.36;39870 B16320.86;40320 B16320.8;31947 B16320.51;34573 B16320.52;40117 B16320.11;40810 B16320.12;40132 B16320.39;40819 B16320.40;44651 B16320.87;44751 B16320.16;44000 B16320.59;45056 B16320.60;45371 B16320.72;45611 B16320.20;45397 B16320.43;45618 B16320.84;46307 B16320.23;46358 B16320.24;45865 B16320.55;46021 B16320.56;46741 B16320.27;46837 B16320.28;46751 B16320.47;46846 B16320.70;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-765343) 67108864, degreeTerms% "14268 1;14272 -1;26919 -1;29634 -1;31854 -1;34360 -1;33899 -1;36130 -1;39870 -1;40320 -1;38749 -1;39768 -1;40117 -1;40810 -1;44271 -1;44557 -1;44651 -1;44751 -1;39631 -1;41807 -1;45371 -1;45611 -1;42414 -1;43056 -1;46307 -1;46358 -1;46453 -1;46555 -1;46741 -1;46837 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14272 B16320.0;26919 B16320.1;29634 B16320.2;31854 B16320.71;34360 B16320.4;33899 B16320.5;36130 B16320.6;39870 B16320.86;40320 B16320.8;38749 B16320.73;39768 B16320.10;40117 B16320.11;40810 B16320.12;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;39631 B16320.17;41807 B16320.18;45371 B16320.72;45611 B16320.20;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B16320.24;46453 B16320.74;46555 B16320.26;46741 B16320.27;46837 B16320.28;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-737503) 67108864, degreeTerms% "14268 1;14271 -1;26979 -1;29656 -1;31866 -1;34369 -1;33899 -1;36130 -1;39870 -1;40320 -1;38792 -1;39778 -1;40132 -1;40819 -1;44271 -1;44557 -1;44651 -1;44751 -1;39694 -1;41824 -1;45397 -1;45618 -1;42414 -1;43056 -1;46307 -1;46358 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14271 B16320.0;26979 B16320.33;29656 B16320.34;31866 B16320.35;34369 B16320.36;33899 B16320.5;36130 B16320.6;39870 B16320.86;40320 B16320.8;38792 B16320.37;39778 B16320.38;40132 B16320.39;40819 B16320.40;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;39694 B16320.41;41824 B16320.42;45397 B16320.43;45618 B16320.84;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B16320.24;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-683411) 67108864, degreeTerms% "14268 1;14270 -1;30792 -1;31619 -1;31947 -1;34573 -1;38749 -1;39768 -1;40117 -1;40810 -1;38792 -1;39778 -1;40132 -1;40819 -1;44271 -1;44557 -1;44651 -1;44751 -1;44358 -1;45718 -1;45865 -1;46021 -1;46453 -1;46555 -1;46741 -1;46837 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14270 B16320.0;30792 B16320.49;31619 B16320.50;31947 B16320.51;34573 B16320.52;38749 B16320.73;39768 B16320.10;40117 B16320.11;40810 B16320.12;38792 B16320.37;39778 B16320.38;40132 B16320.39;40819 B16320.40;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;44358 B16320.53;45718 B16320.54;45865 B16320.55;46021 B16320.56;46453 B16320.74;46555 B16320.26;46741 B16320.27;46837 B16320.28;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1139617) 67108864, degreeTerms% "14268 1;14269 -1;37919 -1;38717 -1;44000 -1;45056 -1;39631 -1;41807 -1;45371 -1;45611 -1;39694 -1;41824 -1;45397 -1;45618 -1;42414 -1;43056 -1;46307 -1;46358 -1;44358 -1;45718 -1;45865 -1;46021 -1;46453 -1;46555 -1;46741 -1;46837 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14269 B16320.0;37919 B16320.57;38717 B16320.58;44000 B16320.59;45056 B16320.60;39631 B16320.17;41807 B16320.18;45371 B16320.72;45611 B16320.20;39694 B16320.41;41824 B16320.42;45397 B16320.43;45618 B16320.84;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B16320.24;44358 B16320.53;45718 B16320.54;45865 B16320.55;46021 B16320.56;46453 B16320.74;46555 B16320.26;46741 B16320.27;46837 B16320.28;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1156313) 67108864, degreeTerms% "14275 1;14281 -1;23161 -1;24089 -1;29638 -1;34362 -1;29647 -1;34367 -1;36132 -1;40322 -1;31620 -1;34574 -1;39771 -1;40812 -1;39775 -1;40816 -1;44558 -1;44753 -1;38719 -1;45057 -1;41809 -1;45612 -1;41819 -1;45617 -1;43059 -1;46360 -1;45719 -1;46022 -1;46557 -1;46839 -1;46562 -1;46844 -1;47040 -1;47155 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14281 B16320.0;23161 B16320.61;24089 B16320.62;29638 B16320.2;34362 B16320.4;29647 B16320.34;34367 B16320.36;36132 B16320.6;40322 B16320.8;31620 B16320.50;34574 B16320.52;39771 B16320.10;40812 B16320.12;39775 B16320.38;40816 B16320.40;44558 B16320.14;44753 B16320.16;38719 B16320.58;45057 B16320.60;41809 B16320.18;45612 B16320.20;41819 B16320.42;45617 B16320.84;43059 B16320.22;46360 B16320.24;45719 B16320.54;46022 B16320.56;46557 B16320.26;46839 B16320.28;46562 B16320.69;46844 B16320.70;47040 B16320.30;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1485811) 67108864, degreeTerms% "14275 1;14280 -1;23389 -1;24089 -1;31859 -1;34362 -1;31864 -1;34367 -1;39872 -1;40322 -1;31948 -1;34574 -1;40120 -1;40812 -1;40129 -1;40816 -1;44653 -1;44753 -1;44001 -1;45057 -1;45376 -1;45612 -1;45391 -1;45617 -1;46310 -1;46360 -1;45866 -1;46022 -1;46743 -1;46839 -1;46749 -1;46844 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14280 B16320.0;23389 B16320.65;24089 B16320.62;31859 B16320.71;34362 B16320.4;31864 B16320.76;34367 B16320.36;39872 B16320.86;40322 B16320.8;31948 B16320.51;34574 B16320.52;40120 B16320.11;40812 B16320.12;40129 B16320.39;40816 B16320.40;44653 B16320.87;44753 B16320.16;44001 B16320.59;45057 B16320.60;45376 B16320.72;45612 B16320.20;45391 B16320.88;45617 B16320.84;46310 B16320.23;46360 B16320.24;45866 B16320.55;46022 B16320.56;46743 B16320.27;46839 B16320.28;46749 B16320.47;46844 B16320.70;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-209169) 16777216, degreeTerms% "14275 1;14279 -1;26927 -1;29638 -1;31859 -1;34362 -1;33902 -1;36132 -1;39872 -1;40322 -1;38770 -1;39771 -1;40120 -1;40812 -1;44273 -1;44558 -1;44653 -1;44753 -1;39640 -1;41809 -1;45376 -1;45612 -1;42417 -1;43059 -1;46310 -1;46360 -1;46476 -1;46557 -1;46743 -1;46839 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14279 B16320.0;26927 B16320.1;29638 B16320.2;31859 B16320.71;34362 B16320.4;33902 B16320.5;36132 B16320.6;39872 B16320.86;40322 B16320.8;38770 B16320.73;39771 B16320.10;40120 B16320.11;40812 B16320.12;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;39640 B16320.17;41809 B16320.18;45376 B16320.72;45612 B16320.20;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B16320.24;46476 B16320.74;46557 B16320.26;46743 B16320.27;46839 B16320.28;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-287641) 16777216, degreeTerms% "14275 1;14278 -1;26944 -1;29647 -1;31864 -1;34367 -1;33902 -1;36132 -1;39872 -1;40322 -1;38758 -1;39775 -1;40129 -1;40816 -1;44273 -1;44558 -1;44653 -1;44753 -1;39649 -1;41819 -1;45391 -1;45617 -1;42417 -1;43059 -1;46310 -1;46360 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14278 B16320.0;26944 B16320.33;29647 B16320.34;31864 B16320.76;34367 B16320.36;33902 B16320.5;36132 B16320.6;39872 B16320.86;40322 B16320.8;38758 B16320.79;39775 B16320.38;40129 B16320.39;40816 B16320.40;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;39649 B16320.41;41819 B16320.42;45391 B16320.88;45617 B16320.84;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B16320.24;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-628925) 67108864, degreeTerms% "14275 1;14277 -1;30793 -1;31620 -1;31948 -1;34574 -1;38770 -1;39771 -1;40120 -1;40812 -1;38758 -1;39775 -1;40129 -1;40816 -1;44273 -1;44558 -1;44653 -1;44753 -1;44359 -1;45719 -1;45866 -1;46022 -1;46476 -1;46557 -1;46743 -1;46839 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14277 B16320.0;30793 B16320.81;31620 B16320.50;31948 B16320.51;34574 B16320.52;38770 B16320.73;39771 B16320.10;40120 B16320.11;40812 B16320.12;38758 B16320.79;39775 B16320.38;40129 B16320.39;40816 B16320.40;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;44359 B16320.82;45719 B16320.54;45866 B16320.55;46022 B16320.56;46476 B16320.74;46557 B16320.26;46743 B16320.27;46839 B16320.28;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1082849) 67108864, degreeTerms% "14275 1;14276 -1;37921 -1;38719 -1;44001 -1;45057 -1;39640 -1;41809 -1;45376 -1;45612 -1;39649 -1;41819 -1;45391 -1;45617 -1;42417 -1;43059 -1;46310 -1;46360 -1;44359 -1;45719 -1;45866 -1;46022 -1;46476 -1;46557 -1;46743 -1;46839 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14276 B16320.0;37921 B16320.57;38719 B16320.58;44001 B16320.59;45057 B16320.60;39640 B16320.17;41809 B16320.18;45376 B16320.72;45612 B16320.20;39649 B16320.41;41819 B16320.42;45391 B16320.88;45617 B16320.84;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B16320.24;44359 B16320.82;45719 B16320.54;45866 B16320.55;46022 B16320.56;46476 B16320.74;46557 B16320.26;46743 B16320.27;46839 B16320.28;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-87689) 4194304, degreeTerms% "14282 1;14287 -1;23162 -1;24090 -1;29657 -2;34376 -2;36139 -1;40328 -1;31623 -1;34582 -1;39780 -2;40821 -2;44560 -1;44754 -1;38704 -1;45046 -1;41830 -2;45619 -2;43065 -1;46361 -1;45721 -1;46024 -1;46565 -2;46847 -2;47041 -1;47156 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14287 B16320.0;23162 B16320.61;24090 B16320.62;29657 B16320.2;34376 B16320.4;29657 B16320.34;34376 B16320.36;36139 B16320.6;40328 B16320.8;31623 B16320.50;34582 B16320.52;39780 B16320.10;40821 B16320.12;39780 B16320.38;40821 B16320.40;44560 B16320.14;44754 B16320.16;38704 B16320.58;45046 B16320.60;41830 B16320.18;45619 B16320.83;41830 B16320.42;45619 B16320.84;43065 B16320.22;46361 B16320.85;45721 B16320.54;46024 B16320.56;46565 B16320.26;46847 B16320.28;46565 B16320.69;46847 B16320.70;47041 B16320.30;47156 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1170985) 67108864, degreeTerms% "14282 1;14286 -1;23390 -1;24090 -1;31867 -2;34376 -2;39881 -1;40328 -1;31959 -1;34582 -1;40145 -2;40821 -2;44664 -1;44754 -1;43972 -1;45046 -1;45403 -2;45619 -2;46329 -1;46361 -1;45868 -1;46024 -1;46752 -2;46847 -2;47094 -1;47156 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14286 B16320.0;23390 B16320.65;24090 B16320.62;31867 B16320.71;34376 B16320.4;31867 B16320.76;34376 B16320.36;39881 B16320.86;40328 B16320.8;31959 B16320.51;34582 B16320.52;40145 B16320.11;40821 B16320.12;40145 B16320.39;40821 B16320.40;44664 B16320.87;44754 B16320.16;43972 B16320.59;45046 B16320.60;45403 B16320.72;45619 B16320.83;45403 B16320.88;45619 B16320.84;46329 B16320.23;46361 B16320.85;45868 B16320.55;46024 B16320.56;46752 B16320.27;46847 B16320.28;46752 B16320.47;46847 B16320.70;47094 B16320.31;47156 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-595041) 33554432, degreeTerms% "14282 1;14285 -1;26980 -1;29657 -1;31867 -1;34376 -1;33931 -1;36139 -1;39881 -1;40328 -1;38794 -1;39780 -1;40145 -1;40821 -1;44276 -1;44560 -1;44664 -1;44754 -1;39668 -1;41830 -1;45403 -1;45619 -1;42451 -1;43065 -1;46329 -1;46361 -1;46504 -1;46565 -1;46752 -1;46847 -1;46953 -1;47041 -1;47094 -1;47156 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14285 B16320.66;26980 B16320.1;29657 B16320.2;31867 B16320.71;34376 B16320.4;33931 B16320.5;36139 B16320.6;39881 B16320.86;40328 B16320.8;38794 B16320.9;39780 B16320.10;40145 B16320.11;40821 B16320.12;44276 B16320.13;44560 B16320.14;44664 B16320.87;44754 B16320.16;39668 B16320.17;41830 B16320.18;45403 B16320.72;45619 B16320.83;42451 B16320.21;43065 B16320.22;46329 B16320.23;46361 B16320.85;46504 B16320.25;46565 B16320.26;46752 B16320.27;46847 B16320.28;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-595041) 33554432, degreeTerms% "14282 1;14285 -1;26980 -1;29657 -1;31867 -1;34376 -1;33931 -1;36139 -1;39881 -1;40328 -1;38794 -1;39780 -1;40145 -1;40821 -1;44276 -1;44560 -1;44664 -1;44754 -1;39668 -1;41830 -1;45403 -1;45619 -1;42451 -1;43065 -1;46329 -1;46361 -1;46504 -1;46565 -1;46752 -1;46847 -1;46953 -1;47041 -1;47094 -1;47156 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1284847) 67108864, degreeTerms% "14282 1;14284 -1;30824 -1;31623 -1;31959 -1;34582 -1;38794 -2;39780 -2;40145 -2;40821 -2;44276 -1;44560 -1;44664 -1;44754 -1;44376 -1;45721 -1;45868 -1;46024 -1;46504 -2;46565 -2;46752 -2;46847 -2;46953 -1;47041 -1;47094 -1;47156 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14284 B16320.0;30824 B16320.49;31623 B16320.50;31959 B16320.51;34582 B16320.52;38794 B16320.9;39780 B16320.10;40145 B16320.11;40821 B16320.12;38794 B16320.37;39780 B16320.38;40145 B16320.39;40821 B16320.40;44276 B16320.13;44560 B16320.14;44664 B16320.87;44754 B16320.16;44376 B16320.53;45721 B16320.54;45868 B16320.55;46024 B16320.56;46504 B16320.25;46565 B16320.26;46752 B16320.27;46847 B16320.28;46504 B16320.45;46565 B16320.69;46752 B16320.47;46847 B16320.70;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1022069) 67108864, degreeTerms% "14282 1;14283 -1;37882 -1;38704 -1;43972 -1;45046 -1;39668 -2;41830 -2;45403 -2;45619 -2;42451 -1;43065 -1;46329 -1;46361 -1;44376 -1;45721 -1;45868 -1;46024 -1;46504 -2;46565 -2;46752 -2;46847 -2;46953 -1;47041 -1;47094 -1;47156 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14283 B16320.0;37882 B16320.57;38704 B16320.58;43972 B16320.59;45046 B16320.60;39668 B16320.17;41830 B16320.18;45403 B16320.72;45619 B16320.83;39668 B16320.41;41830 B16320.42;45403 B16320.88;45619 B16320.84;42451 B16320.21;43065 B16320.22;46329 B16320.23;46361 B16320.85;44376 B16320.53;45721 B16320.54;45868 B16320.55;46024 B16320.56;46504 B16320.25;46565 B16320.26;46752 B16320.27;46847 B16320.28;46504 B16320.45;46565 B16320.69;46752 B16320.47;46847 B16320.70;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-324469) 16777216, degreeTerms% "14288 1;14293 -1;23163 -1;24092 -1;29643 -2;34377 -2;36128 -1;40329 -1;31625 -1;34585 -1;39782 -2;40823 -2;44561 -1;44755 -1;38706 -1;45050 -1;41803 -2;45607 -2;43053 -1;46355 -1;45724 -1;46028 -1;46568 -2;46850 -2;47042 -1;47157 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14293 B16320.0;23163 B16320.61;24092 B16320.62;29643 B16320.2;34377 B16320.4;29643 B16320.34;34377 B16320.36;36128 B16320.6;40329 B16320.8;31625 B16320.50;34585 B16320.52;39782 B16320.10;40823 B16320.12;39782 B16320.38;40823 B16320.40;44561 B16320.14;44755 B16320.16;38706 B16320.58;45050 B16320.60;41803 B16320.18;45607 B16320.20;41803 B16320.42;45607 B16320.44;43053 B16320.22;46355 B16320.24;45724 B16320.54;46028 B16320.56;46568 B16320.26;46850 B16320.28;46568 B16320.69;46850 B16320.70;47042 B16320.30;47157 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-454685) 67108864, degreeTerms% "14288 1;14292 -1;23395 -1;24092 -1;31870 -2;34377 -2;39883 -1;40329 -1;31965 -1;34585 -1;40151 -2;40823 -2;44666 -1;44755 -1;43980 -1;45050 -1;45366 -2;45607 -2;46303 -1;46355 -1;45872 -1;46028 -1;46757 -2;46850 -2;47095 -1;47157 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14292 B16320.0;23395 B16320.65;24092 B16320.62;31870 B16320.71;34377 B16320.4;31870 B16320.76;34377 B16320.36;39883 B16320.86;40329 B16320.8;31965 B16320.51;34585 B16320.52;40151 B16320.11;40823 B16320.12;40151 B16320.39;40823 B16320.40;44666 B16320.87;44755 B16320.16;43980 B16320.59;45050 B16320.60;45366 B16320.72;45607 B16320.20;45366 B16320.88;45607 B16320.44;46303 B16320.23;46355 B16320.24;45872 B16320.55;46028 B16320.56;46757 B16320.27;46850 B16320.28;46757 B16320.47;46850 B16320.70;47095 B16320.31;47157 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-217371) 33554432, degreeTerms% "14288 1;14291 -1;26936 -1;29643 -1;31870 -1;34377 -1;33885 -1;36128 -1;39883 -1;40329 -1;38783 -1;39782 -1;40151 -1;40823 -1;44277 -1;44561 -1;44666 -1;44755 -1;39623 -1;41803 -1;45366 -1;45607 -1;42397 -1;43053 -1;46303 -1;46355 -1;46488 -1;46568 -1;46757 -1;46850 -1;46954 -1;47042 -1;47095 -1;47157 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14291 B16320.66;26936 B16320.1;29643 B16320.2;31870 B16320.71;34377 B16320.4;33885 B16320.5;36128 B16320.6;39883 B16320.86;40329 B16320.8;38783 B16320.73;39782 B16320.10;40151 B16320.11;40823 B16320.12;44277 B16320.13;44561 B16320.14;44666 B16320.87;44755 B16320.16;39623 B16320.17;41803 B16320.18;45366 B16320.72;45607 B16320.20;42397 B16320.21;43053 B16320.22;46303 B16320.23;46355 B16320.24;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-217371) 33554432, degreeTerms% "14288 1;14291 -1;26936 -1;29643 -1;31870 -1;34377 -1;33885 -1;36128 -1;39883 -1;40329 -1;38783 -1;39782 -1;40151 -1;40823 -1;44277 -1;44561 -1;44666 -1;44755 -1;39623 -1;41803 -1;45366 -1;45607 -1;42397 -1;43053 -1;46303 -1;46355 -1;46488 -1;46568 -1;46757 -1;46850 -1;46954 -1;47042 -1;47095 -1;47157 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-339819) 33554432, degreeTerms% "14288 1;14290 -1;30825 -1;31625 -1;31965 -1;34585 -1;38783 -2;39782 -2;40151 -2;40823 -2;44277 -1;44561 -1;44666 -1;44755 -1;44381 -1;45724 -1;45872 -1;46028 -1;46488 -2;46568 -2;46757 -2;46850 -2;46954 -1;47042 -1;47095 -1;47157 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14290 B16320.0;30825 B16320.49;31625 B16320.50;31965 B16320.51;34585 B16320.52;38783 B16320.73;39782 B16320.10;40151 B16320.11;40823 B16320.12;38783 B16320.79;39782 B16320.38;40151 B16320.39;40823 B16320.40;44277 B16320.13;44561 B16320.14;44666 B16320.87;44755 B16320.16;44381 B16320.53;45724 B16320.54;45872 B16320.55;46028 B16320.56;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46488 B16320.80;46568 B16320.69;46757 B16320.47;46850 B16320.70;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-625579) 67108864, degreeTerms% "14288 1;14289 -1;37887 -1;38706 -1;43980 -1;45050 -1;39623 -2;41803 -2;45366 -2;45607 -2;42397 -1;43053 -1;46303 -1;46355 -1;44381 -1;45724 -1;45872 -1;46028 -1;46488 -2;46568 -2;46757 -2;46850 -2;46954 -1;47042 -1;47095 -1;47157 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14289 B16320.0;37887 B16320.57;38706 B16320.58;43980 B16320.59;45050 B16320.60;39623 B16320.17;41803 B16320.18;45366 B16320.72;45607 B16320.20;39623 B16320.41;41803 B16320.42;45366 B16320.88;45607 B16320.44;42397 B16320.21;43053 B16320.22;46303 B16320.23;46355 B16320.24;44381 B16320.53;45724 B16320.54;45872 B16320.55;46028 B16320.56;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46488 B16320.80;46568 B16320.69;46757 B16320.47;46850 B16320.70;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-669825) 33554432, degreeTerms% "14294 1;14300 -1;23164 -1;24093 -1;29648 -1;34378 -1;29658 -1;34380 -1;36138 -1;40331 -1;31621 -1;34583 -1;39781 -1;40822 -1;39784 -1;40824 -1;44562 -1;44756 -1;38708 -1;45051 -1;41821 -1;45621 -1;41828 -1;45622 -1;43064 -1;46363 -1;45716 -1;46027 -1;46567 -1;46849 -1;46569 -1;46851 -1;47043 -1;47158 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14300 B16320.0;23164 B16320.61;24093 B16320.62;29648 B16320.2;34378 B16320.4;29658 B16320.34;34380 B16320.36;36138 B16320.6;40331 B16320.8;31621 B16320.67;34583 B16320.52;39781 B16320.10;40822 B16320.12;39784 B16320.38;40824 B16320.40;44562 B16320.14;44756 B16320.16;38708 B16320.58;45051 B16320.60;41821 B16320.18;45621 B16320.83;41828 B16320.42;45622 B16320.84;43064 B16320.22;46363 B16320.24;45716 B16320.68;46027 B16320.56;46567 B16320.26;46849 B16320.28;46569 B16320.69;46851 B16320.70;47043 B16320.30;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-27479) 2097152, degreeTerms% "14294 1;14299 -1;23396 -1;24093 -1;31871 -1;34378 -1;31876 -1;34380 -1;39884 -1;40331 -1;31963 -1;34583 -1;40150 -1;40822 -1;40153 -1;40824 -1;44667 -1;44756 -1;43981 -1;45051 -1;45393 -1;45621 -1;45401 -1;45622 -1;46324 -1;46363 -1;45871 -1;46027 -1;46756 -1;46849 -1;46758 -1;46851 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14299 B16320.0;23396 B16320.65;24093 B16320.62;31871 B16320.71;34378 B16320.4;31876 B16320.76;34380 B16320.36;39884 B16320.86;40331 B16320.8;31963 B16320.51;34583 B16320.52;40150 B16320.11;40822 B16320.12;40153 B16320.39;40824 B16320.40;44667 B16320.87;44756 B16320.16;43981 B16320.59;45051 B16320.60;45393 B16320.72;45621 B16320.83;45401 B16320.88;45622 B16320.84;46324 B16320.23;46363 B16320.24;45871 B16320.55;46027 B16320.56;46756 B16320.27;46849 B16320.28;46758 B16320.47;46851 B16320.70;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-377439) 33554432, degreeTerms% "14294 1;14298 -1;26945 -1;29648 -1;31871 -1;34378 -1;33915 -1;36138 -1;39884 -1;40331 -1;38759 -1;39781 -1;40150 -1;40822 -1;44278 -1;44562 -1;44667 -1;44756 -1;39644 -1;41821 -1;45393 -1;45621 -1;42437 -1;43064 -1;46324 -1;46363 -1;46460 -1;46567 -1;46756 -1;46849 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14298 B16320.0;26945 B16320.1;29648 B16320.2;31871 B16320.71;34378 B16320.4;33915 B16320.5;36138 B16320.6;39884 B16320.86;40331 B16320.8;38759 B16320.73;39781 B16320.10;40150 B16320.11;40822 B16320.12;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;39644 B16320.17;41821 B16320.18;45393 B16320.72;45621 B16320.83;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B16320.24;46460 B16320.74;46567 B16320.26;46756 B16320.27;46849 B16320.28;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1669117) 67108864, degreeTerms% "14294 1;14297 -1;26981 -1;29658 -1;31876 -1;34380 -1;33915 -1;36138 -1;39884 -1;40331 -1;38793 -1;39784 -1;40153 -1;40824 -1;44278 -1;44562 -1;44667 -1;44756 -1;39674 -1;41828 -1;45401 -1;45622 -1;42437 -1;43064 -1;46324 -1;46363 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14297 B16320.0;26981 B16320.33;29658 B16320.34;31876 B16320.76;34380 B16320.36;33915 B16320.5;36138 B16320.6;39884 B16320.86;40331 B16320.8;38793 B16320.79;39784 B16320.38;40153 B16320.39;40824 B16320.40;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;39674 B16320.41;41828 B16320.42;45401 B16320.88;45622 B16320.84;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B16320.24;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1016899) 67108864, degreeTerms% "14294 1;14296 -1;30794 -1;31621 -1;31963 -1;34583 -1;38759 -1;39781 -1;40150 -1;40822 -1;38793 -1;39784 -1;40153 -1;40824 -1;44278 -1;44562 -1;44667 -1;44756 -1;44353 -1;45716 -1;45871 -1;46027 -1;46460 -1;46567 -1;46756 -1;46849 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14296 B16320.0;30794 B16320.49;31621 B16320.67;31963 B16320.51;34583 B16320.52;38759 B16320.73;39781 B16320.10;40150 B16320.11;40822 B16320.12;38793 B16320.79;39784 B16320.38;40153 B16320.39;40824 B16320.40;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;44353 B16320.53;45716 B16320.68;45871 B16320.55;46027 B16320.56;46460 B16320.74;46567 B16320.26;46756 B16320.27;46849 B16320.28;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-591717) 67108864, degreeTerms% "14294 1;14295 -1;37889 -1;38708 -1;43981 -1;45051 -1;39644 -1;41821 -1;45393 -1;45621 -1;39674 -1;41828 -1;45401 -1;45622 -1;42437 -1;43064 -1;46324 -1;46363 -1;44353 -1;45716 -1;45871 -1;46027 -1;46460 -1;46567 -1;46756 -1;46849 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14295 B16320.0;37889 B16320.57;38708 B16320.58;43981 B16320.59;45051 B16320.60;39644 B16320.17;41821 B16320.18;45393 B16320.72;45621 B16320.83;39674 B16320.41;41828 B16320.42;45401 B16320.88;45622 B16320.84;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B16320.24;44353 B16320.53;45716 B16320.68;45871 B16320.55;46027 B16320.56;46460 B16320.74;46567 B16320.26;46756 B16320.27;46849 B16320.28;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-364367) 33554432, degreeTerms% "14301 1;14306 -1;23165 -1;24094 -1;29639 -2;34381 -2;36125 -1;40332 -1;31626 -1;34592 -1;39791 -2;40828 -2;44564 -1;44757 -1;38713 -1;45061 -1;41797 -2;45600 -2;43050 -1;46351 -1;45727 -1;46039 -1;46570 -2;46852 -2;47044 -1;47159 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14306 B16320.0;23165 B16320.61;24094 B16320.62;29639 B16320.2;34381 B16320.4;29639 B16320.34;34381 B16320.36;36125 B16320.6;40332 B16320.8;31626 B16320.50;34592 B16320.52;39791 B16320.10;40828 B16320.12;39791 B16320.38;40828 B16320.40;44564 B16320.14;44757 B16320.16;38713 B16320.58;45061 B16320.60;41797 B16320.18;45600 B16320.20;41797 B16320.42;45600 B16320.44;43050 B16320.22;46351 B16320.24;45727 B16320.54;46039 B16320.56;46570 B16320.63;46852 B16320.64;46570 B16320.46;46852 B16320.48;47044 B16320.30;47159 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-522915) 67108864, degreeTerms% "14301 1;14305 -1;23417 -1;24094 -1;31882 -2;34381 -2;39886 -1;40332 -1;31989 -1;34592 -1;40190 -2;40828 -2;44670 -1;44757 -1;44029 -1;45061 -1;45356 -2;45600 -2;46298 -1;46351 -1;45883 -1;46039 -1;46777 -2;46852 -2;47097 -1;47159 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14305 B16320.0;23417 B16320.65;24094 B16320.62;31882 B16320.71;34381 B16320.4;31882 B16320.76;34381 B16320.36;39886 B16320.7;40332 B16320.8;31989 B16320.51;34592 B16320.52;40190 B16320.11;40828 B16320.12;40190 B16320.39;40828 B16320.40;44670 B16320.15;44757 B16320.16;44029 B16320.59;45061 B16320.60;45356 B16320.72;45600 B16320.20;45356 B16320.88;45600 B16320.44;46298 B16320.23;46351 B16320.24;45883 B16320.55;46039 B16320.56;46777 B16320.27;46852 B16320.64;46777 B16320.47;46852 B16320.48;47097 B16320.31;47159 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-416003) 33554432, degreeTerms% "14301 1;14304 -1;26928 -1;29639 -1;31882 -1;34381 -1;33877 -1;36125 -1;39886 -1;40332 -1;38776 -1;39791 -1;40190 -1;40828 -1;44281 -1;44564 -1;44670 -1;44757 -1;39618 -1;41797 -1;45356 -1;45600 -1;42389 -1;43050 -1;46298 -1;46351 -1;46483 -1;46570 -1;46777 -1;46852 -1;46956 -1;47044 -1;47097 -1;47159 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14304 B16320.66;26928 B16320.1;29639 B16320.2;31882 B16320.71;34381 B16320.4;33877 B16320.5;36125 B16320.6;39886 B16320.7;40332 B16320.8;38776 B16320.73;39791 B16320.10;40190 B16320.11;40828 B16320.12;44281 B16320.13;44564 B16320.14;44670 B16320.15;44757 B16320.16;39618 B16320.17;41797 B16320.18;45356 B16320.72;45600 B16320.20;42389 B16320.21;43050 B16320.22;46298 B16320.23;46351 B16320.24;46483 B16320.74;46570 B16320.63;46777 B16320.27;46852 B16320.64;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-416003) 33554432, degreeTerms% "14301 1;14304 -1;26928 -1;29639 -1;31882 -1;34381 -1;33877 -1;36125 -1;39886 -1;40332 -1;38776 -1;39791 -1;40190 -1;40828 -1;44281 -1;44564 -1;44670 -1;44757 -1;39618 -1;41797 -1;45356 -1;45600 -1;42389 -1;43050 -1;46298 -1;46351 -1;46483 -1;46570 -1;46777 -1;46852 -1;46956 -1;47044 -1;47097 -1;47159 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-68549) 4194304, degreeTerms% "14301 1;14303 -1;30826 -1;31626 -1;31989 -1;34592 -1;38776 -2;39791 -2;40190 -2;40828 -2;44281 -1;44564 -1;44670 -1;44757 -1;44399 -1;45727 -1;45883 -1;46039 -1;46483 -2;46570 -2;46777 -2;46852 -2;46956 -1;47044 -1;47097 -1;47159 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14303 B16320.0;30826 B16320.49;31626 B16320.50;31989 B16320.51;34592 B16320.52;38776 B16320.73;39791 B16320.10;40190 B16320.11;40828 B16320.12;38776 B16320.79;39791 B16320.38;40190 B16320.39;40828 B16320.40;44281 B16320.13;44564 B16320.14;44670 B16320.15;44757 B16320.16;44399 B16320.53;45727 B16320.54;45883 B16320.55;46039 B16320.56;46483 B16320.74;46570 B16320.63;46777 B16320.27;46852 B16320.64;46483 B16320.80;46570 B16320.46;46777 B16320.47;46852 B16320.48;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-359387) 33554432, degreeTerms% "14301 1;14302 -1;37915 -1;38713 -1;44029 -1;45061 -1;39618 -2;41797 -2;45356 -2;45600 -2;42389 -1;43050 -1;46298 -1;46351 -1;44399 -1;45727 -1;45883 -1;46039 -1;46483 -2;46570 -2;46777 -2;46852 -2;46956 -1;47044 -1;47097 -1;47159 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14302 B16320.0;37915 B16320.57;38713 B16320.58;44029 B16320.59;45061 B16320.60;39618 B16320.17;41797 B16320.18;45356 B16320.72;45600 B16320.20;39618 B16320.41;41797 B16320.42;45356 B16320.88;45600 B16320.44;42389 B16320.21;43050 B16320.22;46298 B16320.23;46351 B16320.24;44399 B16320.53;45727 B16320.54;45883 B16320.55;46039 B16320.56;46483 B16320.74;46570 B16320.63;46777 B16320.27;46852 B16320.64;46483 B16320.80;46570 B16320.46;46777 B16320.47;46852 B16320.48;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2140523) 67108864, degreeTerms% "14307 1;14313 -1;23166 -1;24095 -1;29640 -1;34382 -1;29644 -1;34384 -1;36127 -1;40334 -1;31622 -1;34589 -1;39787 -1;40826 -1;39793 -1;40830 -1;44565 -1;44759 -1;38715 -1;45062 -1;41800 -1;45603 -1;41802 -1;45605 -1;43052 -1;46353 -1;45720 -1;46038 -1;46571 -1;46853 -1;46572 -1;46854 -1;47045 -1;47160 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14313 B16320.0;23166 B16320.61;24095 B16320.62;29640 B16320.2;34382 B16320.4;29644 B16320.34;34384 B16320.36;36127 B16320.6;40334 B16320.8;31622 B16320.67;34589 B16320.52;39787 B16320.10;40826 B16320.12;39793 B16320.38;40830 B16320.40;44565 B16320.14;44759 B16320.16;38715 B16320.58;45062 B16320.60;41800 B16320.18;45603 B16320.20;41802 B16320.42;45605 B16320.44;43052 B16320.22;46353 B16320.24;45720 B16320.68;46038 B16320.56;46571 B16320.26;46853 B16320.28;46572 B16320.46;46854 B16320.48;47045 B16320.30;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1830421) 67108864, degreeTerms% "14307 1;14312 -1;23418 -1;24095 -1;31883 -1;34382 -1;31888 -1;34384 -1;39887 -1;40334 -1;31986 -1;34589 -1;40186 -1;40826 -1;40192 -1;40830 -1;44671 -1;44759 -1;44030 -1;45062 -1;45359 -1;45603 -1;45365 -1;45605 -1;46301 -1;46353 -1;45882 -1;46038 -1;46775 -1;46853 -1;46778 -1;46854 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14312 B16320.0;23418 B16320.65;24095 B16320.62;31883 B16320.71;34382 B16320.4;31888 B16320.76;34384 B16320.36;39887 B16320.86;40334 B16320.8;31986 B16320.51;34589 B16320.52;40186 B16320.11;40826 B16320.12;40192 B16320.39;40830 B16320.40;44671 B16320.87;44759 B16320.16;44030 B16320.59;45062 B16320.60;45359 B16320.72;45603 B16320.20;45365 B16320.88;45605 B16320.44;46301 B16320.23;46353 B16320.24;45882 B16320.55;46038 B16320.56;46775 B16320.27;46853 B16320.28;46778 B16320.47;46854 B16320.48;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1078967) 33554432, degreeTerms% "14307 1;14311 -1;26929 -1;29640 -1;31883 -1;34382 -1;33880 -1;36127 -1;39887 -1;40334 -1;38750 -1;39787 -1;40186 -1;40826 -1;44282 -1;44565 -1;44671 -1;44759 -1;39620 -1;41800 -1;45359 -1;45603 -1;42393 -1;43052 -1;46301 -1;46353 -1;46454 -1;46571 -1;46775 -1;46853 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14311 B16320.0;26929 B16320.1;29640 B16320.2;31883 B16320.71;34382 B16320.4;33880 B16320.5;36127 B16320.6;39887 B16320.86;40334 B16320.8;38750 B16320.73;39787 B16320.10;40186 B16320.11;40826 B16320.12;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;39620 B16320.17;41800 B16320.18;45359 B16320.72;45603 B16320.20;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B16320.24;46454 B16320.74;46571 B16320.26;46775 B16320.27;46853 B16320.28;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2292977) 67108864, degreeTerms% "14307 1;14310 -1;26937 -1;29644 -1;31888 -1;34384 -1;33880 -1;36127 -1;39887 -1;40334 -1;38778 -1;39793 -1;40192 -1;40830 -1;44282 -1;44565 -1;44671 -1;44759 -1;39629 -1;41802 -1;45365 -1;45605 -1;42393 -1;43052 -1;46301 -1;46353 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14310 B16320.0;26937 B16320.33;29644 B16320.34;31888 B16320.76;34384 B16320.36;33880 B16320.5;36127 B16320.6;39887 B16320.86;40334 B16320.8;38778 B16320.79;39793 B16320.38;40192 B16320.39;40830 B16320.40;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;39629 B16320.41;41802 B16320.42;45365 B16320.88;45605 B16320.44;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B16320.24;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-230989) 8388608, degreeTerms% "14307 1;14309 -1;30795 -1;31622 -1;31986 -1;34589 -1;38750 -1;39787 -1;40186 -1;40826 -1;38778 -1;39793 -1;40192 -1;40830 -1;44282 -1;44565 -1;44671 -1;44759 -1;44360 -1;45720 -1;45882 -1;46038 -1;46454 -1;46571 -1;46775 -1;46853 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14309 B16320.0;30795 B16320.49;31622 B16320.67;31986 B16320.51;34589 B16320.52;38750 B16320.73;39787 B16320.10;40186 B16320.11;40826 B16320.12;38778 B16320.79;39793 B16320.38;40192 B16320.39;40830 B16320.40;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;44360 B16320.53;45720 B16320.68;45882 B16320.55;46038 B16320.56;46454 B16320.74;46571 B16320.26;46775 B16320.27;46853 B16320.28;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-998139) 33554432, degreeTerms% "14307 1;14308 -1;37917 -1;38715 -1;44030 -1;45062 -1;39620 -1;41800 -1;45359 -1;45603 -1;39629 -1;41802 -1;45365 -1;45605 -1;42393 -1;43052 -1;46301 -1;46353 -1;44360 -1;45720 -1;45882 -1;46038 -1;46454 -1;46571 -1;46775 -1;46853 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14308 B16320.0;37917 B16320.57;38715 B16320.58;44030 B16320.59;45062 B16320.60;39620 B16320.17;41800 B16320.18;45359 B16320.72;45603 B16320.20;39629 B16320.41;41802 B16320.42;45365 B16320.88;45605 B16320.44;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B16320.24;44360 B16320.53;45720 B16320.68;45882 B16320.55;46038 B16320.56;46454 B16320.74;46571 B16320.26;46775 B16320.27;46853 B16320.28;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-725503) 33554432, degreeTerms% "14314 1;14320 -1;23167 -1;24096 -1;29645 -1;34385 -1;29659 -1;34390 -1;36134 -1;40339 -1;31616 -1;34586 -1;39786 -1;40825 -1;39798 -1;40832 -1;44567 -1;44761 -1;38720 -1;45063 -1;41818 -1;45619 -1;41827 -1;45623 -1;43062 -1;46361 -1;45713 -1;46036 -1;46570 -1;46852 -1;46573 -1;46855 -1;47046 -1;47161 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14320 B16320.0;23167 B16320.61;24096 B16320.62;29645 B16320.2;34385 B16320.4;29659 B16320.34;34390 B16320.36;36134 B16320.6;40339 B16320.8;31616 B16320.67;34586 B16320.52;39786 B16320.10;40825 B16320.12;39798 B16320.38;40832 B16320.40;44567 B16320.14;44761 B16320.16;38720 B16320.58;45063 B16320.60;41818 B16320.18;45619 B16320.20;41827 B16320.42;45623 B16320.44;43062 B16320.22;46361 B16320.24;45713 B16320.68;46036 B16320.56;46570 B16320.26;46852 B16320.28;46573 B16320.69;46855 B16320.70;47046 B16320.30;47161 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1174167) 67108864, degreeTerms% "14314 1;14319 -1;23419 -1;24096 -1;31889 -1;34385 -1;31897 -1;34390 -1;39888 -1;40339 -1;31983 -1;34586 -1;40185 -1;40825 -1;40197 -1;40832 -1;44673 -1;44761 -1;44031 -1;45063 -1;45389 -1;45619 -1;45400 -1;45623 -1;46321 -1;46361 -1;45880 -1;46036 -1;46774 -1;46852 -1;46779 -1;46855 -1;47099 -1;47161 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14319 B16320.0;23419 B16320.65;24096 B16320.62;31889 B16320.71;34385 B16320.4;31897 B16320.35;34390 B16320.36;39888 B16320.86;40339 B16320.8;31983 B16320.51;34586 B16320.52;40185 B16320.11;40825 B16320.12;40197 B16320.39;40832 B16320.40;44673 B16320.87;44761 B16320.16;44031 B16320.59;45063 B16320.60;45389 B16320.72;45619 B16320.20;45400 B16320.43;45623 B16320.44;46321 B16320.23;46361 B16320.24;45880 B16320.55;46036 B16320.56;46774 B16320.27;46852 B16320.28;46779 B16320.47;46855 B16320.70;47099 B16320.31;47161 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16496
end
