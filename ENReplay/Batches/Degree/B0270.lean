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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17280
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import ENReplay.Keys.P046
public import ENReplay.Keys.P066

@[expose] public section

/- ENReplay.Batches.Degree.B0270 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1462313) 67108864, degreeTerms% "15045 1;15048 -1;27130 -1;30208 -1;33975 -1;36370 -1;39057 -1;41441 -1;41975 -2;42740 -2;34208 -1;36563 -1;45470 -1;46009 -1;46574 -1;46825 -1;39370 -1;41805 -1;45347 -1;46070 -1;46240 -1;46549 -1;46675 -2;47014 -2;42587 -1;43248 -1;47401 -1;47480 -1;47539 -1;47594 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15048 B17280.0;27130 B17280.1;30208 B17280.2;33975 B17280.3;36370 B17280.4;34208 B17280.5;36563 B17280.6;41975 B17280.7;42740 B17280.8;39057 B17280.9;41441 B17280.10;41975 B17280.11;42740 B17280.12;45470 B17280.13;46009 B17280.14;46574 B17280.15;46825 B17280.16;39370 B17280.17;41805 B17280.18;45347 B17280.19;46070 B17280.20;42587 B17280.21;43248 B17280.22;46675 B17280.23;47014 B17280.24;46240 B17280.25;46549 B17280.26;46675 B17280.27;47014 B17280.28;47401 B17280.29;47480 B17280.30;47539 B17280.31;47594 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-259055) 16777216, degreeTerms% "15045 1;15047 -1;31085 -1;33821 -1;34208 -1;36563 -1;39057 -1;41441 -1;41975 -1;42740 -1;44225 -1;45283 -1;45470 -2;46009 -2;46574 -1;46825 -1;40092 -1;42328 -1;42587 -1;43248 -1;46240 -1;46549 -1;46675 -1;47014 -1;46659 -1;47346 -1;47401 -2;47480 -2;47539 -1;47594 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15047 B17280.0;31085 B17280.33;33821 B17280.34;34208 B17280.5;36563 B17280.6;39057 B17280.35;41441 B17280.36;41975 B17280.7;42740 B17280.8;44225 B17280.37;45283 B17280.38;45470 B17280.13;46009 B17280.14;45470 B17280.39;46009 B17280.40;46574 B17280.15;46825 B17280.16;40092 B17280.41;42328 B17280.42;42587 B17280.21;43248 B17280.22;46240 B17280.43;46549 B17280.44;46675 B17280.23;47014 B17280.24;46659 B17280.45;47346 B17280.46;47401 B17280.29;47480 B17280.30;47401 B17280.47;47480 B17280.48;47539 B17280.31;47594 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-259055) 16777216, degreeTerms% "15045 1;15047 -1;31085 -1;33821 -1;39057 -1;41441 -1;34208 -1;36563 -1;41975 -1;42740 -1;44225 -1;45283 -1;45470 -2;46009 -2;46574 -1;46825 -1;40092 -1;42328 -1;46240 -1;46549 -1;42587 -1;43248 -1;46675 -1;47014 -1;46659 -1;47346 -1;47401 -2;47480 -2;47539 -1;47594 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15047 B17280.0;31085 B17280.33;33821 B17280.34;34208 B17280.5;36563 B17280.6;39057 B17280.35;41441 B17280.36;41975 B17280.7;42740 B17280.8;44225 B17280.37;45283 B17280.38;45470 B17280.13;46009 B17280.14;45470 B17280.39;46009 B17280.40;46574 B17280.15;46825 B17280.16;40092 B17280.41;42328 B17280.42;42587 B17280.21;43248 B17280.22;46240 B17280.43;46549 B17280.44;46675 B17280.23;47014 B17280.24;46659 B17280.45;47346 B17280.46;47401 B17280.29;47480 B17280.30;47401 B17280.47;47480 B17280.48;47539 B17280.31;47594 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-162333) 8388608, degreeTerms% "15045 1;15046 -1;36856 -1;37488 -1;39370 -2;41805 -2;45347 -1;46070 -1;40092 -2;42328 -2;42587 -2;43248 -2;46240 -2;46549 -2;46675 -2;47014 -2;46659 -1;47346 -1;47401 -2;47480 -2;47539 -1;47594 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15046 B17280.49;36856 B17280.50;37488 B17280.51;39370 B17280.17;41805 B17280.18;39370 B17280.52;41805 B17280.53;45347 B17280.19;46070 B17280.20;40092 B17280.41;42328 B17280.42;42587 B17280.21;43248 B17280.22;46240 B17280.43;46549 B17280.44;46675 B17280.23;47014 B17280.24;40092 B17280.54;42328 B17280.55;46240 B17280.25;46549 B17280.26;42587 B17280.56;43248 B17280.57;46675 B17280.27;47014 B17280.28;46659 B17280.45;47346 B17280.46;47401 B17280.29;47480 B17280.30;47401 B17280.47;47480 B17280.48;47539 B17280.31;47594 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-671993) 67108864, degreeTerms% "15050 1;15056 -1;26416 -1;30209 -1;30212 -1;36371 -1;33823 -1;36565 -1;41445 -1;42742 -1;33806 -1;41442 -1;36566 -1;42744 -1;45284 -1;46010 -1;46012 -1;46827 -1;37489 -1;41806 -1;41810 -1;46072 -1;42329 -1;43250 -1;46551 -1;47017 -1;42316 -1;46552 -1;43251 -1;47018 -1;47348 -1;47482 -1;47486 -1;47595 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15056 B17280.49;26416 B17280.58;30209 B17280.2;30212 B17280.59;36371 B17280.4;33823 B17280.34;36565 B17280.6;41445 B17280.36;42742 B17280.8;33806 B17280.60;41442 B17280.10;36566 B17280.61;42744 B17280.12;45284 B17280.38;46010 B17280.14;46012 B17280.40;46827 B17280.16;37489 B17280.51;41806 B17280.18;41810 B17280.53;46072 B17280.20;42329 B17280.42;43250 B17280.22;46551 B17280.44;47017 B17280.24;42316 B17280.55;46552 B17280.26;43251 B17280.57;47018 B17280.28;47348 B17280.46;47482 B17280.30;47486 B17280.48;47595 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-196689) 16777216, degreeTerms% "15050 1;15055 -1;27131 -1;30209 -1;33977 -1;36371 -1;34210 -1;36565 -1;41977 -1;42742 -1;39034 -1;41442 -1;41981 -1;42744 -1;45471 -1;46010 -1;46576 -1;46827 -1;39371 -1;41806 -1;45350 -1;46072 -1;42589 -1;43250 -1;46678 -1;47017 -1;46205 -1;46552 -1;46683 -1;47018 -1;47402 -1;47482 -1;47540 -1;47595 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15055 B17280.49;27131 B17280.1;30209 B17280.2;33977 B17280.3;36371 B17280.4;34210 B17280.5;36565 B17280.6;41977 B17280.7;42742 B17280.8;39034 B17280.9;41442 B17280.10;41981 B17280.11;42744 B17280.12;45471 B17280.13;46010 B17280.14;46576 B17280.62;46827 B17280.16;39371 B17280.17;41806 B17280.18;45350 B17280.19;46072 B17280.20;42589 B17280.21;43250 B17280.22;46678 B17280.23;47017 B17280.24;46205 B17280.25;46552 B17280.26;46683 B17280.27;47018 B17280.28;47402 B17280.29;47482 B17280.30;47540 B17280.31;47595 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-246905) 16777216, degreeTerms% "15050 1;15054 -1;27138 -1;30212 -1;33977 -1;36371 -1;39066 -1;41445 -1;41977 -1;42742 -1;34213 -1;36566 -1;41981 -1;42744 -1;45478 -1;46012 -1;46576 -1;46827 -1;39379 -1;41810 -1;45350 -1;46072 -1;46246 -1;46551 -1;46678 -1;47017 -1;42591 -1;43251 -1;46683 -1;47018 -1;47406 -1;47486 -1;47540 -1;47595 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15054 B17280.49;27138 B17280.63;30212 B17280.59;33977 B17280.3;36371 B17280.4;39066 B17280.35;41445 B17280.36;41977 B17280.7;42742 B17280.8;34213 B17280.64;36566 B17280.61;41981 B17280.11;42744 B17280.12;45478 B17280.39;46012 B17280.40;46576 B17280.62;46827 B17280.16;39379 B17280.52;41810 B17280.53;45350 B17280.19;46072 B17280.20;46246 B17280.43;46551 B17280.44;46678 B17280.23;47017 B17280.24;42591 B17280.56;43251 B17280.57;46683 B17280.27;47018 B17280.28;47406 B17280.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-214173) 33554432, degreeTerms% "15050 1;15053 -1;31087 -1;33823 -1;34210 -1;36565 -1;39066 -1;41445 -1;41977 -1;42742 -1;44205 -1;45284 -1;45471 -1;46010 -1;45478 -1;46012 -1;46576 -1;46827 -1;40093 -1;42329 -1;42589 -1;43250 -1;46246 -1;46551 -1;46678 -1;47017 -1;46650 -1;47348 -1;47402 -1;47482 -1;47406 -1;47486 -1;47540 -1;47595 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15053 B17280.49;31087 B17280.33;33823 B17280.34;34210 B17280.5;36565 B17280.6;39066 B17280.35;41445 B17280.36;41977 B17280.7;42742 B17280.8;44205 B17280.65;45284 B17280.38;45471 B17280.13;46010 B17280.14;45478 B17280.39;46012 B17280.40;46576 B17280.62;46827 B17280.16;40093 B17280.41;42329 B17280.42;42589 B17280.21;43250 B17280.22;46246 B17280.43;46551 B17280.44;46678 B17280.23;47017 B17280.24;46650 B17280.66;47348 B17280.46;47402 B17280.29;47482 B17280.30;47406 B17280.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-442797) 33554432, degreeTerms% "15050 1;15052 -1;31036 -1;33806 -1;39034 -1;41442 -1;34213 -1;36566 -1;41981 -1;42744 -1;44205 -1;45284 -1;45471 -1;46010 -1;45478 -1;46012 -1;46576 -1;46827 -1;40027 -1;42316 -1;46205 -1;46552 -1;42591 -1;43251 -1;46683 -1;47018 -1;46650 -1;47348 -1;47402 -1;47482 -1;47406 -1;47486 -1;47540 -1;47595 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15052 B17280.49;31036 B17280.67;33806 B17280.60;39034 B17280.9;41442 B17280.10;34213 B17280.64;36566 B17280.61;41981 B17280.11;42744 B17280.12;44205 B17280.65;45284 B17280.38;45471 B17280.13;46010 B17280.14;45478 B17280.39;46012 B17280.40;46576 B17280.62;46827 B17280.16;40027 B17280.54;42316 B17280.55;46205 B17280.25;46552 B17280.26;42591 B17280.56;43251 B17280.57;46683 B17280.27;47018 B17280.28;46650 B17280.66;47348 B17280.46;47402 B17280.29;47482 B17280.30;47406 B17280.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-556263) 33554432, degreeTerms% "15050 1;15051 -1;36857 -1;37489 -1;39371 -1;41806 -1;39379 -1;41810 -1;45350 -1;46072 -1;40093 -1;42329 -1;42589 -1;43250 -1;46246 -1;46551 -1;46678 -1;47017 -1;40027 -1;42316 -1;46205 -1;46552 -1;42591 -1;43251 -1;46683 -1;47018 -1;46650 -1;47348 -1;47402 -1;47482 -1;47406 -1;47486 -1;47540 -1;47595 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15051 B17280.49;36857 B17280.50;37489 B17280.51;39371 B17280.17;41806 B17280.18;39379 B17280.52;41810 B17280.53;45350 B17280.19;46072 B17280.20;40093 B17280.41;42329 B17280.42;42589 B17280.21;43250 B17280.22;46246 B17280.43;46551 B17280.44;46678 B17280.23;47017 B17280.24;40027 B17280.54;42316 B17280.55;46205 B17280.25;46552 B17280.26;42591 B17280.56;43251 B17280.57;46683 B17280.27;47018 B17280.28;46650 B17280.66;47348 B17280.46;47402 B17280.29;47482 B17280.30;47406 B17280.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1186359) 67108864, degreeTerms% "15057 1;15063 -1;26417 -1;30210 -1;30213 -1;36372 -1;33822 -1;36564 -1;41446 -1;42743 -1;33824 -1;41444 -1;36568 -1;42746 -1;45285 -1;46011 -1;46013 -1;46828 -1;37480 -1;41798 -1;41808 -1;46071 -1;42326 -1;43243 -1;46550 -1;47016 -1;42330 -1;46556 -1;43254 -1;47022 -1;47347 -1;47481 -1;47488 -1;47596 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15063 B17280.49;26417 B17280.58;30210 B17280.2;30213 B17280.59;36372 B17280.4;33822 B17280.34;36564 B17280.6;41446 B17280.36;42743 B17280.8;33824 B17280.60;41444 B17280.10;36568 B17280.61;42746 B17280.12;45285 B17280.38;46011 B17280.14;46013 B17280.40;46828 B17280.16;37480 B17280.51;41798 B17280.18;41808 B17280.53;46071 B17280.20;42326 B17280.42;43243 B17280.22;46550 B17280.44;47016 B17280.24;42330 B17280.55;46556 B17280.26;43254 B17280.57;47022 B17280.28;47347 B17280.68;47481 B17280.30;47488 B17280.48;47596 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-673879) 33554432, degreeTerms% "15057 1;15062 -1;27132 -1;30210 -1;33978 -1;36372 -1;34209 -1;36564 -1;41979 -1;42743 -1;39058 -1;41444 -1;41983 -1;42746 -1;45473 -1;46011 -1;46578 -1;46828 -1;39347 -1;41798 -1;45348 -1;46071 -1;42575 -1;43243 -1;46677 -1;47016 -1;46227 -1;46556 -1;46687 -1;47022 -1;47390 -1;47481 -1;47541 -1;47596 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15062 B17280.49;27132 B17280.1;30210 B17280.2;33978 B17280.3;36372 B17280.4;34209 B17280.5;36564 B17280.6;41979 B17280.7;42743 B17280.8;39058 B17280.9;41444 B17280.10;41983 B17280.11;42746 B17280.12;45473 B17280.13;46011 B17280.14;46578 B17280.62;46828 B17280.16;39347 B17280.17;41798 B17280.18;45348 B17280.19;46071 B17280.20;42575 B17280.21;43243 B17280.22;46677 B17280.23;47016 B17280.24;46227 B17280.25;46556 B17280.26;46687 B17280.27;47022 B17280.28;47390 B17280.29;47481 B17280.30;47541 B17280.31;47596 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-281289) 16777216, degreeTerms% "15057 1;15061 -1;27139 -1;30213 -1;33978 -1;36372 -1;39067 -1;41446 -1;41979 -1;42743 -1;34219 -1;36568 -1;41983 -1;42746 -1;45479 -1;46013 -1;46578 -1;46828 -1;39374 -1;41808 -1;45348 -1;46071 -1;46243 -1;46550 -1;46677 -1;47016 -1;42597 -1;43254 -1;46687 -1;47022 -1;47410 -1;47488 -1;47541 -1;47596 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15061 B17280.49;27139 B17280.63;30213 B17280.59;33978 B17280.3;36372 B17280.4;39067 B17280.35;41446 B17280.36;41979 B17280.7;42743 B17280.8;34219 B17280.64;36568 B17280.61;41983 B17280.11;42746 B17280.12;45479 B17280.39;46013 B17280.40;46578 B17280.62;46828 B17280.16;39374 B17280.52;41808 B17280.53;45348 B17280.19;46071 B17280.20;46243 B17280.43;46550 B17280.44;46677 B17280.23;47016 B17280.24;42597 B17280.56;43254 B17280.57;46687 B17280.27;47022 B17280.28;47410 B17280.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-480969) 33554432, degreeTerms% "15057 1;15060 -1;31086 -1;33822 -1;34209 -1;36564 -1;39067 -1;41446 -1;41979 -1;42743 -1;44226 -1;45285 -1;45473 -1;46011 -1;45479 -1;46013 -1;46578 -1;46828 -1;40065 -1;42326 -1;42575 -1;43243 -1;46243 -1;46550 -1;46677 -1;47016 -1;46621 -1;47347 -1;47390 -1;47481 -1;47410 -1;47488 -1;47541 -1;47596 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15060 B17280.49;31086 B17280.33;33822 B17280.34;34209 B17280.5;36564 B17280.6;39067 B17280.35;41446 B17280.36;41979 B17280.7;42743 B17280.8;44226 B17280.37;45285 B17280.38;45473 B17280.13;46011 B17280.14;45479 B17280.39;46013 B17280.40;46578 B17280.62;46828 B17280.16;40065 B17280.41;42326 B17280.42;42575 B17280.21;43243 B17280.22;46243 B17280.43;46550 B17280.44;46677 B17280.23;47016 B17280.24;46621 B17280.45;47347 B17280.68;47390 B17280.29;47481 B17280.30;47410 B17280.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1463853) 67108864, degreeTerms% "15057 1;15059 -1;31088 -1;33824 -1;39058 -1;41444 -1;34219 -1;36568 -1;41983 -1;42746 -1;44226 -1;45285 -1;45473 -1;46011 -1;45479 -1;46013 -1;46578 -1;46828 -1;40072 -1;42330 -1;46227 -1;46556 -1;42597 -1;43254 -1;46687 -1;47022 -1;46621 -1;47347 -1;47390 -1;47481 -1;47410 -1;47488 -1;47541 -1;47596 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15059 B17280.49;31088 B17280.67;33824 B17280.60;39058 B17280.9;41444 B17280.10;34219 B17280.64;36568 B17280.61;41983 B17280.11;42746 B17280.12;44226 B17280.37;45285 B17280.38;45473 B17280.13;46011 B17280.14;45479 B17280.39;46013 B17280.40;46578 B17280.62;46828 B17280.16;40072 B17280.54;42330 B17280.55;46227 B17280.25;46556 B17280.26;42597 B17280.56;43254 B17280.57;46687 B17280.27;47022 B17280.28;46621 B17280.45;47347 B17280.68;47390 B17280.29;47481 B17280.30;47410 B17280.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1172867) 67108864, degreeTerms% "15057 1;15058 -1;36832 -1;37480 -1;39347 -1;41798 -1;39374 -1;41808 -1;45348 -1;46071 -1;40065 -1;42326 -1;42575 -1;43243 -1;46243 -1;46550 -1;46677 -1;47016 -1;40072 -1;42330 -1;46227 -1;46556 -1;42597 -1;43254 -1;46687 -1;47022 -1;46621 -1;47347 -1;47390 -1;47481 -1;47410 -1;47488 -1;47541 -1;47596 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15058 B17280.49;36832 B17280.50;37480 B17280.51;39347 B17280.17;41798 B17280.18;39374 B17280.52;41808 B17280.53;45348 B17280.19;46071 B17280.20;40065 B17280.41;42326 B17280.42;42575 B17280.21;43243 B17280.22;46243 B17280.43;46550 B17280.44;46677 B17280.23;47016 B17280.24;40072 B17280.54;42330 B17280.55;46227 B17280.25;46556 B17280.26;42597 B17280.56;43254 B17280.57;46687 B17280.27;47022 B17280.28;46621 B17280.45;47347 B17280.68;47390 B17280.29;47481 B17280.30;47410 B17280.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-771375) 67108864, degreeTerms% "15064 1;15068 -1;26418 -1;30214 -2;36373 -1;33812 -2;36567 -2;41447 -2;42748 -2;45286 -1;46014 -2;46830 -1;37490 -1;41811 -2;46073 -1;42323 -2;43253 -2;46554 -2;47020 -2;47351 -1;47487 -2;47597 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15068 B17280.49;26418 B17280.58;30214 B17280.2;30214 B17280.59;36373 B17280.4;33812 B17280.34;36567 B17280.6;41447 B17280.36;42748 B17280.8;33812 B17280.60;41447 B17280.10;36567 B17280.61;42748 B17280.12;45286 B17280.38;46014 B17280.14;46014 B17280.40;46830 B17280.16;37490 B17280.51;41811 B17280.18;41811 B17280.53;46073 B17280.20;42323 B17280.69;43253 B17280.22;46554 B17280.44;47020 B17280.24;42323 B17280.70;46554 B17280.26;43253 B17280.57;47020 B17280.28;47351 B17280.71;47487 B17280.30;47487 B17280.48;47597 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-96859) 8388608, degreeTerms% "15064 1;15067 -1;27140 -1;30214 -1;33982 -1;36373 -1;34214 -1;36567 -1;41987 -2;42748 -2;39061 -1;41447 -1;45480 -1;46014 -1;46581 -1;46830 -1;39380 -1;41811 -1;45355 -1;46073 -1;42593 -1;43253 -1;46685 -2;47020 -2;46217 -1;46554 -1;47407 -1;47487 -1;47542 -1;47597 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15067 B17280.0;27140 B17280.1;30214 B17280.2;33982 B17280.3;36373 B17280.4;34214 B17280.5;36567 B17280.6;41987 B17280.7;42748 B17280.8;39061 B17280.9;41447 B17280.10;41987 B17280.11;42748 B17280.12;45480 B17280.13;46014 B17280.14;46581 B17280.15;46830 B17280.16;39380 B17280.17;41811 B17280.18;45355 B17280.19;46073 B17280.20;42593 B17280.21;43253 B17280.22;46685 B17280.23;47020 B17280.24;46217 B17280.25;46554 B17280.26;46685 B17280.27;47020 B17280.28;47407 B17280.29;47487 B17280.30;47542 B17280.31;47597 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-96859) 8388608, degreeTerms% "15064 1;15067 -1;27140 -1;30214 -1;33982 -1;36373 -1;39061 -1;41447 -1;41987 -2;42748 -2;34214 -1;36567 -1;45480 -1;46014 -1;46581 -1;46830 -1;39380 -1;41811 -1;45355 -1;46073 -1;46217 -1;46554 -1;46685 -2;47020 -2;42593 -1;43253 -1;47407 -1;47487 -1;47542 -1;47597 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15067 B17280.0;27140 B17280.1;30214 B17280.2;33982 B17280.3;36373 B17280.4;34214 B17280.5;36567 B17280.6;41987 B17280.7;42748 B17280.8;39061 B17280.9;41447 B17280.10;41987 B17280.11;42748 B17280.12;45480 B17280.13;46014 B17280.14;46581 B17280.15;46830 B17280.16;39380 B17280.17;41811 B17280.18;45355 B17280.19;46073 B17280.20;42593 B17280.21;43253 B17280.22;46685 B17280.23;47020 B17280.24;46217 B17280.25;46554 B17280.26;46685 B17280.27;47020 B17280.28;47407 B17280.29;47487 B17280.30;47542 B17280.31;47597 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-902985) 67108864, degreeTerms% "15064 1;15066 -1;31046 -1;33812 -1;34214 -1;36567 -1;39061 -1;41447 -1;41987 -1;42748 -1;44184 -1;45286 -1;45480 -2;46014 -2;46581 -1;46830 -1;40038 -1;42323 -1;42593 -1;43253 -1;46217 -1;46554 -1;46685 -1;47020 -1;46634 -1;47351 -1;47407 -2;47487 -2;47542 -1;47597 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15066 B17280.0;31046 B17280.33;33812 B17280.34;34214 B17280.5;36567 B17280.6;39061 B17280.35;41447 B17280.36;41987 B17280.7;42748 B17280.8;44184 B17280.37;45286 B17280.38;45480 B17280.13;46014 B17280.14;45480 B17280.39;46014 B17280.40;46581 B17280.15;46830 B17280.16;40038 B17280.41;42323 B17280.69;42593 B17280.21;43253 B17280.22;46217 B17280.43;46554 B17280.44;46685 B17280.23;47020 B17280.24;46634 B17280.45;47351 B17280.71;47407 B17280.29;47487 B17280.30;47407 B17280.47;47487 B17280.48;47542 B17280.31;47597 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-902985) 67108864, degreeTerms% "15064 1;15066 -1;31046 -1;33812 -1;39061 -1;41447 -1;34214 -1;36567 -1;41987 -1;42748 -1;44184 -1;45286 -1;45480 -2;46014 -2;46581 -1;46830 -1;40038 -1;42323 -1;46217 -1;46554 -1;42593 -1;43253 -1;46685 -1;47020 -1;46634 -1;47351 -1;47407 -2;47487 -2;47542 -1;47597 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15066 B17280.0;31046 B17280.33;33812 B17280.34;34214 B17280.5;36567 B17280.6;39061 B17280.35;41447 B17280.36;41987 B17280.7;42748 B17280.8;44184 B17280.37;45286 B17280.38;45480 B17280.13;46014 B17280.14;45480 B17280.39;46014 B17280.40;46581 B17280.15;46830 B17280.16;40038 B17280.41;42323 B17280.69;42593 B17280.21;43253 B17280.22;46217 B17280.43;46554 B17280.44;46685 B17280.23;47020 B17280.24;46634 B17280.45;47351 B17280.71;47407 B17280.29;47487 B17280.30;47407 B17280.47;47487 B17280.48;47542 B17280.31;47597 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-217979) 33554432, degreeTerms% "15064 1;15065 -1;36858 -1;37490 -1;39380 -2;41811 -2;45355 -1;46073 -1;40038 -2;42323 -2;42593 -2;43253 -2;46217 -2;46554 -2;46685 -2;47020 -2;46634 -1;47351 -1;47407 -2;47487 -2;47542 -1;47597 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15065 B17280.49;36858 B17280.50;37490 B17280.51;39380 B17280.17;41811 B17280.18;39380 B17280.52;41811 B17280.53;45355 B17280.19;46073 B17280.20;40038 B17280.41;42323 B17280.69;42593 B17280.21;43253 B17280.22;46217 B17280.43;46554 B17280.44;46685 B17280.23;47020 B17280.24;40038 B17280.54;42323 B17280.70;46217 B17280.25;46554 B17280.26;42593 B17280.56;43253 B17280.57;46685 B17280.27;47020 B17280.28;46634 B17280.45;47351 B17280.71;47407 B17280.29;47487 B17280.30;47407 B17280.47;47487 B17280.48;47542 B17280.31;47597 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1075569) 67108864, degreeTerms% "15069 1;15075 -1;26419 -1;30215 -1;30230 -1;36374 -1;33828 -1;36574 -1;41455 -1;42757 -1;33803 -1;41441 -1;36580 -1;42770 -1;45288 -1;46016 -1;46029 -1;46840 -1;37491 -1;41812 -1;41830 -1;46083 -1;42332 -1;43256 -1;46565 -1;47030 -1;42313 -1;46549 -1;43260 -1;47035 -1;47352 -1;47496 -1;47501 -1;47598 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15075 B17280.49;26419 B17280.58;30215 B17280.2;30230 B17280.59;36374 B17280.4;33828 B17280.34;36574 B17280.6;41455 B17280.36;42757 B17280.8;33803 B17280.60;41441 B17280.72;36580 B17280.61;42770 B17280.12;45288 B17280.38;46016 B17280.14;46029 B17280.40;46840 B17280.16;37491 B17280.51;41812 B17280.18;41830 B17280.53;46083 B17280.20;42332 B17280.42;43256 B17280.22;46565 B17280.44;47030 B17280.24;42313 B17280.55;46549 B17280.73;43260 B17280.57;47035 B17280.28;47352 B17280.74;47496 B17280.30;47501 B17280.48;47598 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1258643) 67108864, degreeTerms% "15069 1;15074 -1;27141 -1;30215 -1;33995 -1;36374 -1;34231 -1;36574 -1;41989 -1;42757 -1;39032 -1;41441 -1;42012 -1;42770 -1;45483 -1;46016 -1;46583 -1;46840 -1;39381 -1;41812 -1;45380 -1;46083 -1;42610 -1;43256 -1;46714 -1;47030 -1;46199 -1;46549 -1;46759 -1;47035 -1;47411 -1;47496 -1;47543 -1;47598 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15074 B17280.49;27141 B17280.1;30215 B17280.2;33995 B17280.3;36374 B17280.4;34231 B17280.5;36574 B17280.6;41989 B17280.7;42757 B17280.8;39032 B17280.9;41441 B17280.72;42012 B17280.11;42770 B17280.12;45483 B17280.13;46016 B17280.14;46583 B17280.62;46840 B17280.16;39381 B17280.17;41812 B17280.18;45380 B17280.19;46083 B17280.20;42610 B17280.21;43256 B17280.22;46714 B17280.23;47030 B17280.24;46199 B17280.25;46549 B17280.73;46759 B17280.27;47035 B17280.28;47411 B17280.29;47496 B17280.30;47543 B17280.31;47598 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-979627) 67108864, degreeTerms% "15069 1;15073 -1;27190 -1;30230 -1;33995 -1;36374 -1;39120 -1;41455 -1;41989 -1;42757 -1;34258 -1;36580 -1;42012 -1;42770 -1;45546 -1;46029 -1;46583 -1;46840 -1;39433 -1;41830 -1;45380 -1;46083 -1;46254 -1;46565 -1;46714 -1;47030 -1;42629 -1;43260 -1;46759 -1;47035 -1;47423 -1;47501 -1;47543 -1;47598 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15073 B17280.49;27190 B17280.63;30230 B17280.59;33995 B17280.3;36374 B17280.4;39120 B17280.35;41455 B17280.36;41989 B17280.7;42757 B17280.8;34258 B17280.64;36580 B17280.61;42012 B17280.11;42770 B17280.12;45546 B17280.39;46029 B17280.40;46583 B17280.62;46840 B17280.16;39433 B17280.52;41830 B17280.53;45380 B17280.19;46083 B17280.20;46254 B17280.75;46565 B17280.44;46714 B17280.23;47030 B17280.24;42629 B17280.56;43260 B17280.57;46759 B17280.27;47035 B17280.28;47423 B17280.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-588115) 67108864, degreeTerms% "15069 1;15072 -1;31092 -1;33828 -1;34231 -1;36574 -1;39120 -1;41455 -1;41989 -1;42757 -1;44198 -1;45288 -1;45483 -1;46016 -1;45546 -1;46029 -1;46583 -1;46840 -1;40094 -1;42332 -1;42610 -1;43256 -1;46254 -1;46565 -1;46714 -1;47030 -1;46644 -1;47352 -1;47411 -1;47496 -1;47423 -1;47501 -1;47543 -1;47598 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15072 B17280.49;31092 B17280.33;33828 B17280.34;34231 B17280.5;36574 B17280.6;39120 B17280.35;41455 B17280.36;41989 B17280.7;42757 B17280.8;44198 B17280.65;45288 B17280.38;45483 B17280.13;46016 B17280.14;45546 B17280.39;46029 B17280.40;46583 B17280.62;46840 B17280.16;40094 B17280.41;42332 B17280.42;42610 B17280.21;43256 B17280.22;46254 B17280.75;46565 B17280.44;46714 B17280.23;47030 B17280.24;46644 B17280.66;47352 B17280.74;47411 B17280.29;47496 B17280.30;47423 B17280.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-396607) 33554432, degreeTerms% "15069 1;15071 -1;31029 -1;33803 -1;39032 -1;41441 -1;34258 -1;36580 -1;42012 -1;42770 -1;44198 -1;45288 -1;45483 -1;46016 -1;45546 -1;46029 -1;46583 -1;46840 -1;40017 -1;42313 -1;46199 -1;46549 -1;42629 -1;43260 -1;46759 -1;47035 -1;46644 -1;47352 -1;47411 -1;47496 -1;47423 -1;47501 -1;47543 -1;47598 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15071 B17280.49;31029 B17280.67;33803 B17280.60;39032 B17280.9;41441 B17280.72;34258 B17280.64;36580 B17280.61;42012 B17280.11;42770 B17280.12;44198 B17280.65;45288 B17280.38;45483 B17280.13;46016 B17280.14;45546 B17280.39;46029 B17280.40;46583 B17280.62;46840 B17280.16;40017 B17280.54;42313 B17280.55;46199 B17280.25;46549 B17280.73;42629 B17280.56;43260 B17280.57;46759 B17280.27;47035 B17280.28;46644 B17280.66;47352 B17280.74;47411 B17280.29;47496 B17280.30;47423 B17280.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1063717) 67108864, degreeTerms% "15069 1;15070 -1;36859 -1;37491 -1;39381 -1;41812 -1;39433 -1;41830 -1;45380 -1;46083 -1;40094 -1;42332 -1;42610 -1;43256 -1;46254 -1;46565 -1;46714 -1;47030 -1;40017 -1;42313 -1;46199 -1;46549 -1;42629 -1;43260 -1;46759 -1;47035 -1;46644 -1;47352 -1;47411 -1;47496 -1;47423 -1;47501 -1;47543 -1;47598 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15070 B17280.49;36859 B17280.50;37491 B17280.51;39381 B17280.17;41812 B17280.18;39433 B17280.52;41830 B17280.53;45380 B17280.19;46083 B17280.20;40094 B17280.41;42332 B17280.42;42610 B17280.21;43256 B17280.22;46254 B17280.75;46565 B17280.44;46714 B17280.23;47030 B17280.24;40017 B17280.54;42313 B17280.55;46199 B17280.25;46549 B17280.73;42629 B17280.56;43260 B17280.57;46759 B17280.27;47035 B17280.28;46644 B17280.66;47352 B17280.74;47411 B17280.29;47496 B17280.30;47423 B17280.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-202373) 67108864, degreeTerms% "15076 1;15082 -1;26420 -1;30216 -1;30231 -1;36375 -1;33826 -1;36570 -1;41456 -1;42758 -1;33809 -1;41443 -1;36582 -1;42772 -1;45289 -1;46018 -1;46030 -1;46841 -1;37481 -1;41799 -1;41825 -1;46077 -1;42327 -1;43244 -1;46559 -1;47025 -1;42316 -1;46555 -1;43263 -1;47039 -1;47348 -1;47490 -1;47502 -1;47599 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15082 B17280.49;26420 B17280.58;30216 B17280.2;30231 B17280.59;36375 B17280.4;33826 B17280.34;36570 B17280.6;41456 B17280.36;42758 B17280.8;33809 B17280.60;41443 B17280.72;36582 B17280.61;42772 B17280.12;45289 B17280.38;46018 B17280.14;46030 B17280.40;46841 B17280.16;37481 B17280.51;41799 B17280.18;41825 B17280.53;46077 B17280.20;42327 B17280.42;43244 B17280.22;46559 B17280.44;47025 B17280.24;42316 B17280.70;46555 B17280.73;43263 B17280.57;47039 B17280.28;47348 B17280.68;47490 B17280.30;47502 B17280.76;47599 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (107249) 33554432, degreeTerms% "15076 1;15081 -1;27142 -1;30216 -1;33996 -1;36375 -1;34221 -1;36570 -1;41991 -1;42758 -1;39035 -1;41443 -1;42014 -1;42772 -1;45485 -1;46018 -1;46585 -1;46841 -1;39348 -1;41799 -1;45358 -1;46077 -1;42577 -1;43244 -1;46703 -1;47025 -1;46203 -1;46555 -1;46763 -1;47039 -1;47391 -1;47490 -1;47544 -1;47599 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15081 B17280.49;27142 B17280.1;30216 B17280.2;33996 B17280.3;36375 B17280.4;34221 B17280.5;36570 B17280.6;41991 B17280.7;42758 B17280.8;39035 B17280.9;41443 B17280.72;42014 B17280.11;42772 B17280.12;45485 B17280.13;46018 B17280.14;46585 B17280.62;46841 B17280.16;39348 B17280.17;41799 B17280.18;45358 B17280.19;46077 B17280.20;42577 B17280.21;43244 B17280.22;46703 B17280.23;47025 B17280.24;46203 B17280.25;46555 B17280.73;46763 B17280.27;47039 B17280.28;47391 B17280.29;47490 B17280.30;47544 B17280.31;47599 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-54465) 4194304, degreeTerms% "15076 1;15080 -1;27191 -1;30231 -1;33996 -1;36375 -1;39121 -1;41456 -1;41991 -1;42758 -1;34264 -1;36582 -1;42014 -1;42772 -1;45547 -1;46030 -1;46585 -1;46841 -1;39413 -1;41825 -1;45358 -1;46077 -1;46253 -1;46559 -1;46703 -1;47025 -1;42635 -1;43263 -1;46763 -1;47039 -1;47427 -1;47502 -1;47544 -1;47599 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15080 B17280.49;27191 B17280.63;30231 B17280.59;33996 B17280.3;36375 B17280.4;39121 B17280.35;41456 B17280.36;41991 B17280.7;42758 B17280.8;34264 B17280.64;36582 B17280.61;42014 B17280.11;42772 B17280.12;45547 B17280.39;46030 B17280.40;46585 B17280.62;46841 B17280.16;39413 B17280.52;41825 B17280.53;45358 B17280.19;46077 B17280.20;46253 B17280.75;46559 B17280.44;46703 B17280.23;47025 B17280.24;42635 B17280.56;43263 B17280.57;46763 B17280.27;47039 B17280.28;47427 B17280.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-139539) 67108864, degreeTerms% "15076 1;15079 -1;31090 -1;33826 -1;34221 -1;36570 -1;39121 -1;41456 -1;41991 -1;42758 -1;44207 -1;45289 -1;45485 -1;46018 -1;45547 -1;46030 -1;46585 -1;46841 -1;40066 -1;42327 -1;42577 -1;43244 -1;46253 -1;46559 -1;46703 -1;47025 -1;46617 -1;47348 -1;47391 -1;47490 -1;47427 -1;47502 -1;47544 -1;47599 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15079 B17280.49;31090 B17280.33;33826 B17280.34;34221 B17280.5;36570 B17280.6;39121 B17280.35;41456 B17280.36;41991 B17280.7;42758 B17280.8;44207 B17280.65;45289 B17280.38;45485 B17280.13;46018 B17280.14;45547 B17280.39;46030 B17280.40;46585 B17280.62;46841 B17280.16;40066 B17280.41;42327 B17280.42;42577 B17280.21;43244 B17280.22;46253 B17280.75;46559 B17280.44;46703 B17280.23;47025 B17280.24;46617 B17280.45;47348 B17280.68;47391 B17280.29;47490 B17280.30;47427 B17280.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7393) 1048576, degreeTerms% "15076 1;15078 -1;31039 -1;33809 -1;39035 -1;41443 -1;34264 -1;36582 -1;42014 -1;42772 -1;44207 -1;45289 -1;45485 -1;46018 -1;45547 -1;46030 -1;46585 -1;46841 -1;40022 -1;42316 -1;46203 -1;46555 -1;42635 -1;43263 -1;46763 -1;47039 -1;46617 -1;47348 -1;47391 -1;47490 -1;47427 -1;47502 -1;47544 -1;47599 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15078 B17280.49;31039 B17280.67;33809 B17280.60;39035 B17280.9;41443 B17280.72;34264 B17280.64;36582 B17280.61;42014 B17280.11;42772 B17280.12;44207 B17280.65;45289 B17280.38;45485 B17280.13;46018 B17280.14;45547 B17280.39;46030 B17280.40;46585 B17280.62;46841 B17280.16;40022 B17280.54;42316 B17280.70;46203 B17280.25;46555 B17280.73;42635 B17280.56;43263 B17280.57;46763 B17280.27;47039 B17280.28;46617 B17280.45;47348 B17280.68;47391 B17280.29;47490 B17280.30;47427 B17280.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-283593) 67108864, degreeTerms% "15076 1;15077 -1;36833 -1;37481 -1;39348 -1;41799 -1;39413 -1;41825 -1;45358 -1;46077 -1;40066 -1;42327 -1;42577 -1;43244 -1;46253 -1;46559 -1;46703 -1;47025 -1;40022 -1;42316 -1;46203 -1;46555 -1;42635 -1;43263 -1;46763 -1;47039 -1;46617 -1;47348 -1;47391 -1;47490 -1;47427 -1;47502 -1;47544 -1;47599 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15077 B17280.49;36833 B17280.50;37481 B17280.51;39348 B17280.17;41799 B17280.18;39413 B17280.52;41825 B17280.53;45358 B17280.19;46077 B17280.20;40066 B17280.41;42327 B17280.42;42577 B17280.21;43244 B17280.22;46253 B17280.75;46559 B17280.44;46703 B17280.23;47025 B17280.24;40022 B17280.54;42316 B17280.70;46203 B17280.25;46555 B17280.73;42635 B17280.56;43263 B17280.57;46763 B17280.27;47039 B17280.28;46617 B17280.45;47348 B17280.68;47391 B17280.29;47490 B17280.30;47427 B17280.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-366637) 33554432, degreeTerms% "15083 1;15087 -1;26421 -1;30218 -2;36376 -1;33808 -2;36576 -2;41447 -2;42759 -2;45290 -1;46019 -2;46842 -1;37492 -1;41816 -2;46084 -1;42317 -2;43257 -2;46554 -2;47031 -2;47353 -1;47498 -2;47600 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15087 B17280.49;26421 B17280.58;30218 B17280.2;30218 B17280.59;36376 B17280.4;33808 B17280.34;36576 B17280.6;41447 B17280.77;42759 B17280.8;33808 B17280.60;41447 B17280.72;36576 B17280.61;42759 B17280.12;45290 B17280.38;46019 B17280.14;46019 B17280.40;46842 B17280.16;37492 B17280.51;41816 B17280.18;41816 B17280.53;46084 B17280.20;42317 B17280.42;43257 B17280.22;46554 B17280.78;47031 B17280.24;42317 B17280.55;46554 B17280.73;43257 B17280.57;47031 B17280.28;47353 B17280.79;47498 B17280.30;47498 B17280.48;47600 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-749909) 67108864, degreeTerms% "15083 1;15086 -1;27148 -1;30218 -1;33998 -1;36376 -1;34234 -1;36576 -1;41993 -2;42759 -2;39043 -1;41447 -1;45490 -1;46019 -1;46586 -1;46842 -1;39389 -1;41816 -1;45382 -1;46084 -1;42612 -1;43257 -1;46719 -2;47031 -2;46212 -1;46554 -1;47414 -1;47498 -1;47545 -1;47600 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15086 B17280.0;27148 B17280.1;30218 B17280.2;33998 B17280.3;36376 B17280.4;34234 B17280.5;36576 B17280.6;41993 B17280.7;42759 B17280.8;39043 B17280.9;41447 B17280.72;41993 B17280.11;42759 B17280.12;45490 B17280.13;46019 B17280.14;46586 B17280.15;46842 B17280.16;39389 B17280.17;41816 B17280.18;45382 B17280.19;46084 B17280.20;42612 B17280.21;43257 B17280.22;46719 B17280.23;47031 B17280.24;46212 B17280.25;46554 B17280.73;46719 B17280.27;47031 B17280.28;47414 B17280.29;47498 B17280.30;47545 B17280.31;47600 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-749909) 67108864, degreeTerms% "15083 1;15086 -1;27148 -1;30218 -1;33998 -1;36376 -1;39043 -1;41447 -1;41993 -2;42759 -2;34234 -1;36576 -1;45490 -1;46019 -1;46586 -1;46842 -1;39389 -1;41816 -1;45382 -1;46084 -1;46212 -1;46554 -1;46719 -2;47031 -2;42612 -1;43257 -1;47414 -1;47498 -1;47545 -1;47600 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15086 B17280.0;27148 B17280.1;30218 B17280.2;33998 B17280.3;36376 B17280.4;34234 B17280.5;36576 B17280.6;41993 B17280.7;42759 B17280.8;39043 B17280.9;41447 B17280.72;41993 B17280.11;42759 B17280.12;45490 B17280.13;46019 B17280.14;46586 B17280.15;46842 B17280.16;39389 B17280.17;41816 B17280.18;45382 B17280.19;46084 B17280.20;42612 B17280.21;43257 B17280.22;46719 B17280.23;47031 B17280.24;46212 B17280.25;46554 B17280.73;46719 B17280.27;47031 B17280.28;47414 B17280.29;47498 B17280.30;47545 B17280.31;47600 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-57009) 4194304, degreeTerms% "15083 1;15085 -1;31038 -1;33808 -1;34234 -1;36576 -1;39043 -1;41447 -1;41993 -1;42759 -1;44200 -1;45290 -1;45490 -2;46019 -2;46586 -1;46842 -1;40028 -1;42317 -1;42612 -1;43257 -1;46212 -1;46554 -1;46719 -1;47031 -1;46646 -1;47353 -1;47414 -2;47498 -2;47545 -1;47600 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15085 B17280.0;31038 B17280.33;33808 B17280.34;34234 B17280.5;36576 B17280.6;39043 B17280.35;41447 B17280.77;41993 B17280.7;42759 B17280.8;44200 B17280.37;45290 B17280.38;45490 B17280.13;46019 B17280.14;45490 B17280.39;46019 B17280.40;46586 B17280.15;46842 B17280.16;40028 B17280.41;42317 B17280.42;42612 B17280.21;43257 B17280.22;46212 B17280.43;46554 B17280.78;46719 B17280.23;47031 B17280.24;46646 B17280.45;47353 B17280.79;47414 B17280.29;47498 B17280.30;47414 B17280.47;47498 B17280.48;47545 B17280.31;47600 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-57009) 4194304, degreeTerms% "15083 1;15085 -1;31038 -1;33808 -1;39043 -1;41447 -1;34234 -1;36576 -1;41993 -1;42759 -1;44200 -1;45290 -1;45490 -2;46019 -2;46586 -1;46842 -1;40028 -1;42317 -1;46212 -1;46554 -1;42612 -1;43257 -1;46719 -1;47031 -1;46646 -1;47353 -1;47414 -2;47498 -2;47545 -1;47600 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15085 B17280.0;31038 B17280.33;33808 B17280.34;34234 B17280.5;36576 B17280.6;39043 B17280.35;41447 B17280.77;41993 B17280.7;42759 B17280.8;44200 B17280.37;45290 B17280.38;45490 B17280.13;46019 B17280.14;45490 B17280.39;46019 B17280.40;46586 B17280.15;46842 B17280.16;40028 B17280.41;42317 B17280.42;42612 B17280.21;43257 B17280.22;46212 B17280.43;46554 B17280.78;46719 B17280.23;47031 B17280.24;46646 B17280.45;47353 B17280.79;47414 B17280.29;47498 B17280.30;47414 B17280.47;47498 B17280.48;47545 B17280.31;47600 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-149127) 16777216, degreeTerms% "15083 1;15084 -1;36860 -1;37492 -1;39389 -2;41816 -2;45382 -1;46084 -1;40028 -2;42317 -2;42612 -2;43257 -2;46212 -2;46554 -2;46719 -2;47031 -2;46646 -1;47353 -1;47414 -2;47498 -2;47545 -1;47600 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15084 B17280.49;36860 B17280.50;37492 B17280.51;39389 B17280.17;41816 B17280.18;39389 B17280.52;41816 B17280.53;45382 B17280.19;46084 B17280.20;40028 B17280.41;42317 B17280.42;42612 B17280.21;43257 B17280.22;46212 B17280.43;46554 B17280.78;46719 B17280.23;47031 B17280.24;40028 B17280.54;42317 B17280.55;46212 B17280.25;46554 B17280.73;42612 B17280.56;43257 B17280.57;46719 B17280.27;47031 B17280.28;46646 B17280.45;47353 B17280.79;47414 B17280.29;47498 B17280.30;47414 B17280.47;47498 B17280.48;47545 B17280.31;47600 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1173723) 67108864, degreeTerms% "15088 1;15094 -1;26422 -1;30219 -1;30223 -1;36377 -1;33829 -1;36579 -1;41453 -1;42761 -1;33807 -1;41448 -1;36571 -1;42765 -1;45291 -1;46020 -1;46025 -1;46843 -1;37482 -1;41814 -1;41803 -1;46078 -1;42331 -1;43259 -1;46568 -1;47034 -1;42315 -1;46553 -1;43245 -1;47026 -1;47350 -1;47500 -1;47493 -1;47601 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15094 B17280.49;26422 B17280.58;30219 B17280.2;30223 B17280.59;36377 B17280.4;33829 B17280.34;36579 B17280.6;41453 B17280.77;42761 B17280.8;33807 B17280.60;41448 B17280.72;36571 B17280.61;42765 B17280.12;45291 B17280.38;46020 B17280.14;46025 B17280.40;46843 B17280.16;37482 B17280.80;41814 B17280.18;41803 B17280.53;46078 B17280.81;42331 B17280.69;43259 B17280.22;46568 B17280.44;47034 B17280.24;42315 B17280.55;46553 B17280.73;43245 B17280.57;47026 B17280.28;47350 B17280.82;47500 B17280.30;47493 B17280.48;47601 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1164151) 67108864, degreeTerms% "15088 1;15093 -1;27149 -1;30219 -1;33999 -1;36377 -1;34240 -1;36579 -1;41995 -1;42761 -1;39044 -1;41448 -1;42003 -1;42765 -1;45491 -1;46020 -1;46588 -1;46843 -1;39384 -1;41814 -1;45362 -1;46078 -1;42618 -1;43259 -1;46723 -1;47034 -1;46208 -1;46553 -1;46708 -1;47026 -1;47418 -1;47500 -1;47546 -1;47601 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15093 B17280.49;27149 B17280.1;30219 B17280.2;33999 B17280.3;36377 B17280.4;34240 B17280.5;36579 B17280.6;41995 B17280.7;42761 B17280.8;39044 B17280.9;41448 B17280.72;42003 B17280.11;42765 B17280.12;45491 B17280.13;46020 B17280.14;46588 B17280.62;46843 B17280.16;39384 B17280.17;41814 B17280.18;45362 B17280.83;46078 B17280.81;42618 B17280.21;43259 B17280.22;46723 B17280.23;47034 B17280.24;46208 B17280.25;46553 B17280.73;46708 B17280.27;47026 B17280.28;47418 B17280.29;47500 B17280.30;47546 B17280.31;47601 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1363815) 67108864, degreeTerms% "15088 1;15092 -1;27157 -1;30223 -1;33999 -1;36377 -1;39076 -1;41453 -1;41995 -1;42761 -1;34224 -1;36571 -1;42003 -1;42765 -1;45511 -1;46025 -1;46588 -1;46843 -1;39356 -1;41803 -1;45362 -1;46078 -1;46234 -1;46568 -1;46723 -1;47034 -1;42579 -1;43245 -1;46708 -1;47026 -1;47396 -1;47493 -1;47546 -1;47601 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15092 B17280.49;27157 B17280.63;30223 B17280.59;33999 B17280.3;36377 B17280.4;39076 B17280.35;41453 B17280.77;41995 B17280.7;42761 B17280.8;34224 B17280.64;36571 B17280.61;42003 B17280.11;42765 B17280.12;45511 B17280.39;46025 B17280.40;46588 B17280.62;46843 B17280.16;39356 B17280.52;41803 B17280.53;45362 B17280.83;46078 B17280.81;46234 B17280.43;46568 B17280.44;46723 B17280.23;47034 B17280.24;42579 B17280.56;43245 B17280.57;46708 B17280.27;47026 B17280.28;47396 B17280.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-983999) 67108864, degreeTerms% "15088 1;15091 -1;31093 -1;33829 -1;34240 -1;36579 -1;39076 -1;41453 -1;41995 -1;42761 -1;44206 -1;45291 -1;45491 -1;46020 -1;45511 -1;46025 -1;46588 -1;46843 -1;40073 -1;42331 -1;42618 -1;43259 -1;46234 -1;46568 -1;46723 -1;47034 -1;46614 -1;47350 -1;47418 -1;47500 -1;47396 -1;47493 -1;47546 -1;47601 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15091 B17280.49;31093 B17280.33;33829 B17280.34;34240 B17280.5;36579 B17280.6;39076 B17280.35;41453 B17280.77;41995 B17280.7;42761 B17280.8;44206 B17280.65;45291 B17280.38;45491 B17280.13;46020 B17280.14;45511 B17280.39;46025 B17280.40;46588 B17280.62;46843 B17280.16;40073 B17280.41;42331 B17280.69;42618 B17280.21;43259 B17280.22;46234 B17280.43;46568 B17280.44;46723 B17280.23;47034 B17280.24;46614 B17280.66;47350 B17280.82;47418 B17280.29;47500 B17280.30;47396 B17280.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-521355) 33554432, degreeTerms% "15088 1;15090 -1;31037 -1;33807 -1;39044 -1;41448 -1;34224 -1;36571 -1;42003 -1;42765 -1;44206 -1;45291 -1;45491 -1;46020 -1;45511 -1;46025 -1;46588 -1;46843 -1;40021 -1;42315 -1;46208 -1;46553 -1;42579 -1;43245 -1;46708 -1;47026 -1;46614 -1;47350 -1;47418 -1;47500 -1;47396 -1;47493 -1;47546 -1;47601 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15090 B17280.49;31037 B17280.67;33807 B17280.60;39044 B17280.9;41448 B17280.72;34224 B17280.64;36571 B17280.61;42003 B17280.11;42765 B17280.12;44206 B17280.65;45291 B17280.38;45491 B17280.13;46020 B17280.14;45511 B17280.39;46025 B17280.40;46588 B17280.62;46843 B17280.16;40021 B17280.54;42315 B17280.55;46208 B17280.25;46553 B17280.73;42579 B17280.56;43245 B17280.57;46708 B17280.27;47026 B17280.28;46614 B17280.66;47350 B17280.82;47418 B17280.29;47500 B17280.30;47396 B17280.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-681491) 33554432, degreeTerms% "15088 1;15089 -1;36834 -1;37482 -1;39384 -1;41814 -1;39356 -1;41803 -1;45362 -1;46078 -1;40073 -1;42331 -1;42618 -1;43259 -1;46234 -1;46568 -1;46723 -1;47034 -1;40021 -1;42315 -1;46208 -1;46553 -1;42579 -1;43245 -1;46708 -1;47026 -1;46614 -1;47350 -1;47418 -1;47500 -1;47396 -1;47493 -1;47546 -1;47601 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15089 B17280.49;36834 B17280.84;37482 B17280.80;39384 B17280.17;41814 B17280.18;39356 B17280.52;41803 B17280.53;45362 B17280.83;46078 B17280.81;40073 B17280.41;42331 B17280.69;42618 B17280.21;43259 B17280.22;46234 B17280.43;46568 B17280.44;46723 B17280.23;47034 B17280.24;40021 B17280.54;42315 B17280.55;46208 B17280.25;46553 B17280.73;42579 B17280.56;43245 B17280.57;46708 B17280.27;47026 B17280.28;46614 B17280.66;47350 B17280.82;47418 B17280.29;47500 B17280.30;47396 B17280.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1166959) 67108864, degreeTerms% "15095 1;15101 -1;26423 -1;30220 -1;30232 -1;36378 -1;33814 -1;36577 -1;41457 -1;42763 -1;33804 -1;41445 -1;36581 -1;42774 -1;45284 -1;46021 -1;46031 -1;46846 -1;37493 -1;41817 -1;41831 -1;46085 -1;42324 -1;43258 -1;46566 -1;47032 -1;42314 -1;46551 -1;43262 -1;47037 -1;47348 -1;47499 -1;47502 -1;47602 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15101 B17280.49;26423 B17280.58;30220 B17280.2;30232 B17280.59;36378 B17280.4;33814 B17280.34;36577 B17280.6;41457 B17280.36;42763 B17280.8;33804 B17280.60;41445 B17280.72;36581 B17280.61;42774 B17280.12;45284 B17280.85;46021 B17280.14;46031 B17280.40;46846 B17280.16;37493 B17280.51;41817 B17280.18;41831 B17280.53;46085 B17280.20;42324 B17280.69;43258 B17280.22;46566 B17280.44;47032 B17280.24;42314 B17280.70;46551 B17280.73;43262 B17280.57;47037 B17280.28;47348 B17280.74;47499 B17280.30;47502 B17280.48;47602 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-999679) 67108864, degreeTerms% "15095 1;15100 -1;27150 -1;30220 -1;34004 -1;36378 -1;34235 -1;36577 -1;41999 -1;42763 -1;39038 -1;41445 -1;42018 -1;42774 -1;45492 -1;46021 -1;46591 -1;46846 -1;39390 -1;41817 -1;45388 -1;46085 -1;42614 -1;43258 -1;46721 -1;47032 -1;46201 -1;46551 -1;46761 -1;47037 -1;47415 -1;47499 -1;47547 -1;47602 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15100 B17280.49;27150 B17280.1;30220 B17280.2;34004 B17280.3;36378 B17280.4;34235 B17280.5;36577 B17280.6;41999 B17280.7;42763 B17280.8;39038 B17280.9;41445 B17280.72;42018 B17280.11;42774 B17280.12;45492 B17280.13;46021 B17280.14;46591 B17280.62;46846 B17280.16;39390 B17280.17;41817 B17280.18;45388 B17280.19;46085 B17280.20;42614 B17280.21;43258 B17280.22;46721 B17280.23;47032 B17280.24;46201 B17280.25;46551 B17280.73;46761 B17280.27;47037 B17280.28;47415 B17280.29;47499 B17280.30;47547 B17280.31;47602 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-849173) 67108864, degreeTerms% "15095 1;15099 -1;27192 -1;30232 -1;34004 -1;36378 -1;39100 -1;41457 -1;41999 -1;42763 -1;34259 -1;36581 -1;42018 -1;42774 -1;45548 -1;46031 -1;46591 -1;46846 -1;39434 -1;41831 -1;45388 -1;46085 -1;46224 -1;46566 -1;46721 -1;47032 -1;42631 -1;43262 -1;46761 -1;47037 -1;47424 -1;47502 -1;47547 -1;47602 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15099 B17280.49;27192 B17280.63;30232 B17280.59;34004 B17280.3;36378 B17280.4;39100 B17280.35;41457 B17280.36;41999 B17280.7;42763 B17280.8;34259 B17280.64;36581 B17280.61;42018 B17280.11;42774 B17280.12;45548 B17280.39;46031 B17280.40;46591 B17280.62;46846 B17280.16;39434 B17280.52;41831 B17280.53;45388 B17280.19;46085 B17280.20;46224 B17280.43;46566 B17280.44;46721 B17280.23;47032 B17280.24;42631 B17280.56;43262 B17280.57;46761 B17280.27;47037 B17280.28;47424 B17280.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-332277) 16777216, degreeTerms% "15095 1;15098 -1;31048 -1;33814 -1;34235 -1;36577 -1;39100 -1;41457 -1;41999 -1;42763 -1;44180 -1;45284 -1;45492 -1;46021 -1;45548 -1;46031 -1;46591 -1;46846 -1;40039 -1;42324 -1;42614 -1;43258 -1;46224 -1;46566 -1;46721 -1;47032 -1;46631 -1;47348 -1;47415 -1;47499 -1;47424 -1;47502 -1;47547 -1;47602 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15098 B17280.49;31048 B17280.33;33814 B17280.34;34235 B17280.5;36577 B17280.6;39100 B17280.35;41457 B17280.36;41999 B17280.7;42763 B17280.8;44180 B17280.65;45284 B17280.85;45492 B17280.13;46021 B17280.14;45548 B17280.39;46031 B17280.40;46591 B17280.62;46846 B17280.16;40039 B17280.41;42324 B17280.69;42614 B17280.21;43258 B17280.22;46224 B17280.43;46566 B17280.44;46721 B17280.23;47032 B17280.24;46631 B17280.66;47348 B17280.74;47415 B17280.29;47499 B17280.30;47424 B17280.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-25257) 1048576, degreeTerms% "15095 1;15097 -1;31030 -1;33804 -1;39038 -1;41445 -1;34259 -1;36581 -1;42018 -1;42774 -1;44180 -1;45284 -1;45492 -1;46021 -1;45548 -1;46031 -1;46591 -1;46846 -1;40018 -1;42314 -1;46201 -1;46551 -1;42631 -1;43262 -1;46761 -1;47037 -1;46631 -1;47348 -1;47415 -1;47499 -1;47424 -1;47502 -1;47547 -1;47602 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15097 B17280.49;31030 B17280.67;33804 B17280.60;39038 B17280.9;41445 B17280.72;34259 B17280.64;36581 B17280.61;42018 B17280.11;42774 B17280.12;44180 B17280.65;45284 B17280.85;45492 B17280.13;46021 B17280.14;45548 B17280.39;46031 B17280.40;46591 B17280.62;46846 B17280.16;40018 B17280.54;42314 B17280.70;46201 B17280.25;46551 B17280.73;42631 B17280.56;43262 B17280.57;46761 B17280.27;47037 B17280.28;46631 B17280.66;47348 B17280.74;47415 B17280.29;47499 B17280.30;47424 B17280.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1347339) 67108864, degreeTerms% "15095 1;15096 -1;36861 -1;37493 -1;39390 -1;41817 -1;39434 -1;41831 -1;45388 -1;46085 -1;40039 -1;42324 -1;42614 -1;43258 -1;46224 -1;46566 -1;46721 -1;47032 -1;40018 -1;42314 -1;46201 -1;46551 -1;42631 -1;43262 -1;46761 -1;47037 -1;46631 -1;47348 -1;47415 -1;47499 -1;47424 -1;47502 -1;47547 -1;47602 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15096 B17280.49;36861 B17280.50;37493 B17280.51;39390 B17280.17;41817 B17280.18;39434 B17280.52;41831 B17280.53;45388 B17280.19;46085 B17280.20;40039 B17280.41;42324 B17280.69;42614 B17280.21;43258 B17280.22;46224 B17280.43;46566 B17280.44;46721 B17280.23;47032 B17280.24;40018 B17280.54;42314 B17280.70;46201 B17280.25;46551 B17280.73;42631 B17280.56;43262 B17280.57;46761 B17280.27;47037 B17280.28;46631 B17280.66;47348 B17280.74;47415 B17280.29;47499 B17280.30;47424 B17280.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1230493) 67108864, degreeTerms% "15102 1;15108 -1;26424 -1;30221 -1;30233 -1;36379 -1;33825 -1;36569 -1;41459 -1;42764 -1;33830 -1;41449 -1;36586 -1;42779 -1;45292 -1;46024 -1;46033 -1;46847 -1;37477 -1;41797 -1;41823 -1;46075 -1;42325 -1;43242 -1;46558 -1;47024 -1;42328 -1;46570 -1;43267 -1;47046 -1;47346 -1;47489 -1;47503 -1;47603 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15108 B17280.49;26424 B17280.58;30221 B17280.2;30233 B17280.59;36379 B17280.4;33825 B17280.34;36569 B17280.6;41459 B17280.36;42764 B17280.8;33830 B17280.60;41449 B17280.72;36586 B17280.61;42779 B17280.12;45292 B17280.38;46024 B17280.14;46033 B17280.40;46847 B17280.16;37477 B17280.51;41797 B17280.18;41823 B17280.53;46075 B17280.20;42325 B17280.42;43242 B17280.22;46558 B17280.44;47024 B17280.24;42328 B17280.70;46570 B17280.73;43267 B17280.57;47046 B17280.28;47346 B17280.86;47489 B17280.30;47503 B17280.76;47603 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-894197) 33554432, degreeTerms% "15102 1;15107 -1;27151 -1;30221 -1;34005 -1;36379 -1;34220 -1;36569 -1;42001 -1;42764 -1;39068 -1;41449 -1;42026 -1;42779 -1;45506 -1;46024 -1;46594 -1;46847 -1;39345 -1;41797 -1;45356 -1;46075 -1;42574 -1;43242 -1;46702 -1;47024 -1;46225 -1;46570 -1;46777 -1;47046 -1;47389 -1;47489 -1;47548 -1;47603 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15107 B17280.49;27151 B17280.1;30221 B17280.2;34005 B17280.3;36379 B17280.4;34220 B17280.5;36569 B17280.6;42001 B17280.87;42764 B17280.8;39068 B17280.9;41449 B17280.72;42026 B17280.11;42779 B17280.12;45506 B17280.13;46024 B17280.14;46594 B17280.88;46847 B17280.16;39345 B17280.17;41797 B17280.18;45356 B17280.19;46075 B17280.20;42574 B17280.21;43242 B17280.22;46702 B17280.23;47024 B17280.24;46225 B17280.25;46570 B17280.73;46777 B17280.27;47046 B17280.28;47389 B17280.29;47489 B17280.30;47548 B17280.31;47603 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-58905) 4194304, degreeTerms% "15102 1;15106 -1;27193 -1;30233 -1;34005 -1;36379 -1;39122 -1;41459 -1;42001 -1;42764 -1;34285 -1;36586 -1;42026 -1;42779 -1;45551 -1;46033 -1;46594 -1;46847 -1;39408 -1;41823 -1;45356 -1;46075 -1;46252 -1;46558 -1;46702 -1;47024 -1;42662 -1;43267 -1;46777 -1;47046 -1;47431 -1;47503 -1;47548 -1;47603 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15106 B17280.49;27193 B17280.63;30233 B17280.59;34005 B17280.3;36379 B17280.4;39122 B17280.35;41459 B17280.36;42001 B17280.87;42764 B17280.8;34285 B17280.64;36586 B17280.61;42026 B17280.11;42779 B17280.12;45551 B17280.39;46033 B17280.40;46594 B17280.88;46847 B17280.16;39408 B17280.52;41823 B17280.53;45356 B17280.19;46075 B17280.20;46252 B17280.75;46558 B17280.44;46702 B17280.23;47024 B17280.24;42662 B17280.56;43267 B17280.57;46777 B17280.27;47046 B17280.28;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-837891) 33554432, degreeTerms% "15102 1;15105 -1;31089 -1;33825 -1;34220 -1;36569 -1;39122 -1;41459 -1;42001 -1;42764 -1;44227 -1;45292 -1;45506 -1;46024 -1;45551 -1;46033 -1;46594 -1;46847 -1;40059 -1;42325 -1;42574 -1;43242 -1;46252 -1;46558 -1;46702 -1;47024 -1;46609 -1;47346 -1;47389 -1;47489 -1;47431 -1;47503 -1;47548 -1;47603 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15105 B17280.49;31089 B17280.33;33825 B17280.34;34220 B17280.5;36569 B17280.6;39122 B17280.35;41459 B17280.36;42001 B17280.87;42764 B17280.8;44227 B17280.37;45292 B17280.38;45506 B17280.13;46024 B17280.14;45551 B17280.39;46033 B17280.40;46594 B17280.88;46847 B17280.16;40059 B17280.41;42325 B17280.42;42574 B17280.21;43242 B17280.22;46252 B17280.75;46558 B17280.44;46702 B17280.23;47024 B17280.24;46609 B17280.45;47346 B17280.86;47389 B17280.29;47489 B17280.30;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-744775) 33554432, degreeTerms% "15102 1;15104 -1;31094 -1;33830 -1;39068 -1;41449 -1;34285 -1;36586 -1;42026 -1;42779 -1;44227 -1;45292 -1;45506 -1;46024 -1;45551 -1;46033 -1;46594 -1;46847 -1;40067 -1;42328 -1;46225 -1;46570 -1;42662 -1;43267 -1;46777 -1;47046 -1;46609 -1;47346 -1;47389 -1;47489 -1;47431 -1;47503 -1;47548 -1;47603 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15104 B17280.49;31094 B17280.67;33830 B17280.60;39068 B17280.9;41449 B17280.72;34285 B17280.64;36586 B17280.61;42026 B17280.11;42779 B17280.12;44227 B17280.37;45292 B17280.38;45506 B17280.13;46024 B17280.14;45551 B17280.39;46033 B17280.40;46594 B17280.88;46847 B17280.16;40067 B17280.54;42328 B17280.70;46225 B17280.25;46570 B17280.73;42662 B17280.56;43267 B17280.57;46777 B17280.27;47046 B17280.28;46609 B17280.45;47346 B17280.86;47389 B17280.29;47489 B17280.30;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-736181) 67108864, degreeTerms% "15102 1;15103 -1;36825 -1;37477 -1;39345 -1;41797 -1;39408 -1;41823 -1;45356 -1;46075 -1;40059 -1;42325 -1;42574 -1;43242 -1;46252 -1;46558 -1;46702 -1;47024 -1;40067 -1;42328 -1;46225 -1;46570 -1;42662 -1;43267 -1;46777 -1;47046 -1;46609 -1;47346 -1;47389 -1;47489 -1;47431 -1;47503 -1;47548 -1;47603 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15103 B17280.49;36825 B17280.50;37477 B17280.51;39345 B17280.17;41797 B17280.18;39408 B17280.52;41823 B17280.53;45356 B17280.19;46075 B17280.20;40059 B17280.41;42325 B17280.42;42574 B17280.21;43242 B17280.22;46252 B17280.75;46558 B17280.44;46702 B17280.23;47024 B17280.24;40067 B17280.54;42328 B17280.70;46225 B17280.25;46570 B17280.73;42662 B17280.56;43267 B17280.57;46777 B17280.27;47046 B17280.28;46609 B17280.45;47346 B17280.86;47389 B17280.29;47489 B17280.30;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-156135) 67108864, degreeTerms% "15109 1;15113 -1;26425 -1;30224 -2;36381 -1;33827 -2;36573 -2;41454 -2;42767 -2;45293 -1;46026 -2;46848 -1;37478 -1;41801 -2;46080 -1;42326 -2;43247 -2;46563 -2;47029 -2;47347 -1;47495 -2;47604 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15113 B17280.49;26425 B17280.58;30224 B17280.2;30224 B17280.59;36381 B17280.4;33827 B17280.34;36573 B17280.6;41454 B17280.77;42767 B17280.8;33827 B17280.60;41454 B17280.72;36573 B17280.61;42767 B17280.12;45293 B17280.38;46026 B17280.14;46026 B17280.40;46848 B17280.16;37478 B17280.51;41801 B17280.18;41801 B17280.53;46080 B17280.20;42326 B17280.69;43247 B17280.22;46563 B17280.44;47029 B17280.24;42326 B17280.70;46563 B17280.26;43247 B17280.57;47029 B17280.28;47347 B17280.86;47495 B17280.30;47495 B17280.48;47604 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-136415) 8388608, degreeTerms% "15109 1;15112 -1;27158 -1;30224 -1;34007 -1;36381 -1;34230 -1;36573 -1;42005 -2;42767 -2;39077 -1;41454 -1;45512 -1;46026 -1;46595 -1;46848 -1;39351 -1;41801 -1;45360 -1;46080 -1;42585 -1;43247 -1;46712 -2;47029 -2;46230 -1;46563 -1;47400 -1;47495 -1;47549 -1;47604 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15112 B17280.0;27158 B17280.1;30224 B17280.2;34007 B17280.3;36381 B17280.4;34230 B17280.5;36573 B17280.6;42005 B17280.7;42767 B17280.8;39077 B17280.9;41454 B17280.72;42005 B17280.11;42767 B17280.12;45512 B17280.13;46026 B17280.14;46595 B17280.15;46848 B17280.16;39351 B17280.17;41801 B17280.18;45360 B17280.19;46080 B17280.20;42585 B17280.21;43247 B17280.22;46712 B17280.23;47029 B17280.24;46230 B17280.25;46563 B17280.26;46712 B17280.27;47029 B17280.28;47400 B17280.29;47495 B17280.30;47549 B17280.31;47604 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-136415) 8388608, degreeTerms% "15109 1;15112 -1;27158 -1;30224 -1;34007 -1;36381 -1;39077 -1;41454 -1;42005 -2;42767 -2;34230 -1;36573 -1;45512 -1;46026 -1;46595 -1;46848 -1;39351 -1;41801 -1;45360 -1;46080 -1;46230 -1;46563 -1;46712 -2;47029 -2;42585 -1;43247 -1;47400 -1;47495 -1;47549 -1;47604 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15112 B17280.0;27158 B17280.1;30224 B17280.2;34007 B17280.3;36381 B17280.4;34230 B17280.5;36573 B17280.6;42005 B17280.7;42767 B17280.8;39077 B17280.9;41454 B17280.72;42005 B17280.11;42767 B17280.12;45512 B17280.13;46026 B17280.14;46595 B17280.15;46848 B17280.16;39351 B17280.17;41801 B17280.18;45360 B17280.19;46080 B17280.20;42585 B17280.21;43247 B17280.22;46712 B17280.23;47029 B17280.24;46230 B17280.25;46563 B17280.26;46712 B17280.27;47029 B17280.28;47400 B17280.29;47495 B17280.30;47549 B17280.31;47604 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-676341) 67108864, degreeTerms% "15109 1;15111 -1;31091 -1;33827 -1;34230 -1;36573 -1;39077 -1;41454 -1;42005 -1;42767 -1;44228 -1;45293 -1;45512 -2;46026 -2;46595 -1;46848 -1;40060 -1;42326 -1;42585 -1;43247 -1;46230 -1;46563 -1;46712 -1;47029 -1;46610 -1;47347 -1;47400 -2;47495 -2;47549 -1;47604 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15111 B17280.0;31091 B17280.33;33827 B17280.34;34230 B17280.5;36573 B17280.6;39077 B17280.35;41454 B17280.77;42005 B17280.7;42767 B17280.8;44228 B17280.37;45293 B17280.38;45512 B17280.13;46026 B17280.14;45512 B17280.39;46026 B17280.40;46595 B17280.15;46848 B17280.16;40060 B17280.41;42326 B17280.69;42585 B17280.21;43247 B17280.22;46230 B17280.43;46563 B17280.44;46712 B17280.23;47029 B17280.24;46610 B17280.45;47347 B17280.86;47400 B17280.29;47495 B17280.30;47400 B17280.47;47495 B17280.48;47549 B17280.31;47604 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-676341) 67108864, degreeTerms% "15109 1;15111 -1;31091 -1;33827 -1;39077 -1;41454 -1;34230 -1;36573 -1;42005 -1;42767 -1;44228 -1;45293 -1;45512 -2;46026 -2;46595 -1;46848 -1;40060 -1;42326 -1;46230 -1;46563 -1;42585 -1;43247 -1;46712 -1;47029 -1;46610 -1;47347 -1;47400 -2;47495 -2;47549 -1;47604 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15111 B17280.0;31091 B17280.33;33827 B17280.34;34230 B17280.5;36573 B17280.6;39077 B17280.35;41454 B17280.77;42005 B17280.7;42767 B17280.8;44228 B17280.37;45293 B17280.38;45512 B17280.13;46026 B17280.14;45512 B17280.39;46026 B17280.40;46595 B17280.15;46848 B17280.16;40060 B17280.41;42326 B17280.69;42585 B17280.21;43247 B17280.22;46230 B17280.43;46563 B17280.44;46712 B17280.23;47029 B17280.24;46610 B17280.45;47347 B17280.86;47400 B17280.29;47495 B17280.30;47400 B17280.47;47495 B17280.48;47549 B17280.31;47604 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-53385) 33554432, degreeTerms% "15109 1;15110 -1;36826 -1;37478 -1;39351 -2;41801 -2;45360 -1;46080 -1;40060 -2;42326 -2;42585 -2;43247 -2;46230 -2;46563 -2;46712 -2;47029 -2;46610 -1;47347 -1;47400 -2;47495 -2;47549 -1;47604 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15110 B17280.49;36826 B17280.50;37478 B17280.51;39351 B17280.17;41801 B17280.18;39351 B17280.52;41801 B17280.53;45360 B17280.19;46080 B17280.20;40060 B17280.41;42326 B17280.69;42585 B17280.21;43247 B17280.22;46230 B17280.43;46563 B17280.44;46712 B17280.23;47029 B17280.24;40060 B17280.54;42326 B17280.70;46230 B17280.25;46563 B17280.26;42585 B17280.56;43247 B17280.57;46712 B17280.27;47029 B17280.28;46610 B17280.45;47347 B17280.86;47400 B17280.29;47495 B17280.30;47400 B17280.47;47495 B17280.48;47549 B17280.31;47604 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17328
end
end

/- ENReplay.Batches.Degree.B0271 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-558561) 33554432, degreeTerms% "15114 1;15120 -1;26426 -1;30225 -1;30234 -1;36383 -1;33813 -1;36572 -1;41458 -1;42769 -1;33815 -1;41451 -1;36585 -1;42781 -1;45287 -1;46027 -1;46034 -1;46851 -1;37483 -1;41804 -1;41826 -1;46079 -1;42320 -1;43246 -1;46561 -1;47027 -1;42321 -1;46567 -1;43266 -1;47043 -1;47349 -1;47494 -1;47504 -1;47605 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15120 B17280.49;26426 B17280.58;30225 B17280.2;30234 B17280.59;36383 B17280.4;33813 B17280.34;36572 B17280.6;41458 B17280.77;42769 B17280.8;33815 B17280.60;41451 B17280.72;36585 B17280.61;42781 B17280.12;45287 B17280.90;46027 B17280.14;46034 B17280.40;46851 B17280.16;37483 B17280.51;41804 B17280.18;41826 B17280.53;46079 B17280.20;42320 B17280.69;43246 B17280.22;46561 B17280.44;47027 B17280.24;42321 B17280.70;46567 B17280.73;43266 B17280.57;47043 B17280.28;47349 B17280.86;47494 B17280.30;47504 B17280.48;47605 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-881595) 67108864, degreeTerms% "15114 1;15119 -1;27159 -1;30225 -1;34012 -1;36383 -1;34225 -1;36572 -1;42006 -1;42769 -1;39071 -1;41451 -1;42028 -1;42781 -1;45513 -1;46027 -1;46596 -1;46851 -1;39357 -1;41804 -1;45368 -1;46079 -1;42581 -1;43246 -1;46710 -1;47027 -1;46215 -1;46567 -1;46772 -1;47043 -1;47397 -1;47494 -1;47550 -1;47605 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15119 B17280.49;27159 B17280.1;30225 B17280.2;34012 B17280.3;36383 B17280.4;34225 B17280.5;36572 B17280.6;42006 B17280.7;42769 B17280.8;39071 B17280.9;41451 B17280.72;42028 B17280.11;42781 B17280.12;45513 B17280.13;46027 B17280.14;46596 B17280.62;46851 B17280.16;39357 B17280.17;41804 B17280.18;45368 B17280.19;46079 B17280.20;42581 B17280.21;43246 B17280.22;46710 B17280.23;47027 B17280.24;46215 B17280.25;46567 B17280.73;46772 B17280.27;47043 B17280.28;47397 B17280.29;47494 B17280.30;47550 B17280.31;47605 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-113491) 8388608, degreeTerms% "15114 1;15118 -1;27194 -1;30234 -1;34012 -1;36383 -1;39101 -1;41458 -1;42006 -1;42769 -1;34270 -1;36585 -1;42028 -1;42781 -1;45552 -1;46034 -1;46596 -1;46851 -1;39414 -1;41826 -1;45368 -1;46079 -1;46220 -1;46561 -1;46710 -1;47027 -1;42648 -1;43266 -1;46772 -1;47043 -1;47430 -1;47504 -1;47550 -1;47605 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15118 B17280.49;27194 B17280.63;30234 B17280.59;34012 B17280.3;36383 B17280.4;39101 B17280.35;41458 B17280.77;42006 B17280.7;42769 B17280.8;34270 B17280.64;36585 B17280.61;42028 B17280.11;42781 B17280.12;45552 B17280.39;46034 B17280.40;46596 B17280.62;46851 B17280.16;39414 B17280.52;41826 B17280.53;45368 B17280.19;46079 B17280.20;46220 B17280.43;46561 B17280.44;46710 B17280.23;47027 B17280.24;42648 B17280.56;43266 B17280.57;46772 B17280.27;47043 B17280.28;47430 B17280.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-506261) 33554432, degreeTerms% "15114 1;15117 -1;31047 -1;33813 -1;34225 -1;36572 -1;39101 -1;41458 -1;42006 -1;42769 -1;44185 -1;45287 -1;45513 -1;46027 -1;45552 -1;46034 -1;46596 -1;46851 -1;40032 -1;42320 -1;42581 -1;43246 -1;46220 -1;46561 -1;46710 -1;47027 -1;46612 -1;47349 -1;47397 -1;47494 -1;47430 -1;47504 -1;47550 -1;47605 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15117 B17280.49;31047 B17280.33;33813 B17280.34;34225 B17280.5;36572 B17280.6;39101 B17280.35;41458 B17280.77;42006 B17280.7;42769 B17280.8;44185 B17280.37;45287 B17280.90;45513 B17280.13;46027 B17280.14;45552 B17280.39;46034 B17280.40;46596 B17280.62;46851 B17280.16;40032 B17280.41;42320 B17280.69;42581 B17280.21;43246 B17280.22;46220 B17280.43;46561 B17280.44;46710 B17280.23;47027 B17280.24;46612 B17280.45;47349 B17280.86;47397 B17280.29;47494 B17280.30;47430 B17280.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-126299) 16777216, degreeTerms% "15114 1;15116 -1;31049 -1;33815 -1;39071 -1;41451 -1;34270 -1;36585 -1;42028 -1;42781 -1;44185 -1;45287 -1;45513 -1;46027 -1;45552 -1;46034 -1;46596 -1;46851 -1;40033 -1;42321 -1;46215 -1;46567 -1;42648 -1;43266 -1;46772 -1;47043 -1;46612 -1;47349 -1;47397 -1;47494 -1;47430 -1;47504 -1;47550 -1;47605 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15116 B17280.49;31049 B17280.67;33815 B17280.60;39071 B17280.9;41451 B17280.72;34270 B17280.64;36585 B17280.61;42028 B17280.11;42781 B17280.12;44185 B17280.37;45287 B17280.90;45513 B17280.13;46027 B17280.14;45552 B17280.39;46034 B17280.40;46596 B17280.62;46851 B17280.16;40033 B17280.54;42321 B17280.70;46215 B17280.25;46567 B17280.73;42648 B17280.56;43266 B17280.57;46772 B17280.27;47043 B17280.28;46612 B17280.45;47349 B17280.86;47397 B17280.29;47494 B17280.30;47430 B17280.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-506183) 33554432, degreeTerms% "15114 1;15115 -1;36835 -1;37483 -1;39357 -1;41804 -1;39414 -1;41826 -1;45368 -1;46079 -1;40032 -1;42320 -1;42581 -1;43246 -1;46220 -1;46561 -1;46710 -1;47027 -1;40033 -1;42321 -1;46215 -1;46567 -1;42648 -1;43266 -1;46772 -1;47043 -1;46612 -1;47349 -1;47397 -1;47494 -1;47430 -1;47504 -1;47550 -1;47605 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15115 B17280.49;36835 B17280.50;37483 B17280.51;39357 B17280.17;41804 B17280.18;39414 B17280.52;41826 B17280.53;45368 B17280.19;46079 B17280.20;40032 B17280.41;42320 B17280.69;42581 B17280.21;43246 B17280.22;46220 B17280.43;46561 B17280.44;46710 B17280.23;47027 B17280.24;40033 B17280.54;42321 B17280.70;46215 B17280.25;46567 B17280.73;42648 B17280.56;43266 B17280.57;46772 B17280.27;47043 B17280.28;46612 B17280.45;47349 B17280.86;47397 B17280.29;47494 B17280.30;47430 B17280.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-556279) 67108864, degreeTerms% "15121 1;15125 -1;26427 -1;30235 -2;36384 -1;33810 -2;36583 -2;41455 -2;42784 -2;45283 -1;46036 -2;46855 -1;37494 -1;41832 -2;46087 -1;42318 -2;43265 -2;46565 -2;47041 -2;47346 -1;47503 -2;47606 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15125 B17280.49;26427 B17280.58;30235 B17280.2;30235 B17280.59;36384 B17280.4;33810 B17280.34;36583 B17280.6;41455 B17280.77;42784 B17280.8;33810 B17280.60;41455 B17280.72;36583 B17280.61;42784 B17280.12;45283 B17280.90;46036 B17280.14;46036 B17280.40;46855 B17280.16;37494 B17280.51;41832 B17280.18;41832 B17280.53;46087 B17280.20;42318 B17280.69;43265 B17280.22;46565 B17280.78;47041 B17280.24;42318 B17280.70;46565 B17280.73;43265 B17280.57;47041 B17280.28;47346 B17280.71;47503 B17280.30;47503 B17280.48;47606 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-344447) 33554432, degreeTerms% "15121 1;15124 -1;27195 -1;30235 -1;34025 -1;36384 -1;34265 -1;36583 -1;42030 -2;42784 -2;39095 -1;41455 -1;45555 -1;46036 -1;46598 -1;46855 -1;39435 -1;41832 -1;45406 -1;46087 -1;42644 -1;43265 -1;46770 -2;47041 -2;46213 -1;46565 -1;47428 -1;47503 -1;47551 -1;47606 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15124 B17280.0;27195 B17280.1;30235 B17280.2;34025 B17280.3;36384 B17280.4;34265 B17280.5;36583 B17280.6;42030 B17280.7;42784 B17280.8;39095 B17280.9;41455 B17280.72;42030 B17280.11;42784 B17280.12;45555 B17280.13;46036 B17280.14;46598 B17280.15;46855 B17280.16;39435 B17280.17;41832 B17280.18;45406 B17280.19;46087 B17280.20;42644 B17280.21;43265 B17280.22;46770 B17280.23;47041 B17280.24;46213 B17280.25;46565 B17280.73;46770 B17280.27;47041 B17280.28;47428 B17280.29;47503 B17280.30;47551 B17280.31;47606 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-344447) 33554432, degreeTerms% "15121 1;15124 -1;27195 -1;30235 -1;34025 -1;36384 -1;39095 -1;41455 -1;42030 -2;42784 -2;34265 -1;36583 -1;45555 -1;46036 -1;46598 -1;46855 -1;39435 -1;41832 -1;45406 -1;46087 -1;46213 -1;46565 -1;46770 -2;47041 -2;42644 -1;43265 -1;47428 -1;47503 -1;47551 -1;47606 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15124 B17280.0;27195 B17280.1;30235 B17280.2;34025 B17280.3;36384 B17280.4;34265 B17280.5;36583 B17280.6;42030 B17280.7;42784 B17280.8;39095 B17280.9;41455 B17280.72;42030 B17280.11;42784 B17280.12;45555 B17280.13;46036 B17280.14;46598 B17280.15;46855 B17280.16;39435 B17280.17;41832 B17280.18;45406 B17280.19;46087 B17280.20;42644 B17280.21;43265 B17280.22;46770 B17280.23;47041 B17280.24;46213 B17280.25;46565 B17280.73;46770 B17280.27;47041 B17280.28;47428 B17280.29;47503 B17280.30;47551 B17280.31;47606 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-422735) 67108864, degreeTerms% "15121 1;15123 -1;31040 -1;33810 -1;34265 -1;36583 -1;39095 -1;41455 -1;42030 -1;42784 -1;44178 -1;45283 -1;45555 -2;46036 -2;46598 -1;46855 -1;40029 -1;42318 -1;42644 -1;43265 -1;46213 -1;46565 -1;46770 -1;47041 -1;46629 -1;47346 -1;47428 -2;47503 -2;47551 -1;47606 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15123 B17280.0;31040 B17280.33;33810 B17280.34;34265 B17280.5;36583 B17280.6;39095 B17280.35;41455 B17280.77;42030 B17280.7;42784 B17280.8;44178 B17280.37;45283 B17280.90;45555 B17280.13;46036 B17280.14;45555 B17280.39;46036 B17280.40;46598 B17280.15;46855 B17280.16;40029 B17280.41;42318 B17280.69;42644 B17280.21;43265 B17280.22;46213 B17280.43;46565 B17280.78;46770 B17280.23;47041 B17280.24;46629 B17280.45;47346 B17280.71;47428 B17280.29;47503 B17280.30;47428 B17280.47;47503 B17280.48;47551 B17280.31;47606 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-422735) 67108864, degreeTerms% "15121 1;15123 -1;31040 -1;33810 -1;39095 -1;41455 -1;34265 -1;36583 -1;42030 -1;42784 -1;44178 -1;45283 -1;45555 -2;46036 -2;46598 -1;46855 -1;40029 -1;42318 -1;46213 -1;46565 -1;42644 -1;43265 -1;46770 -1;47041 -1;46629 -1;47346 -1;47428 -2;47503 -2;47551 -1;47606 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15123 B17280.0;31040 B17280.33;33810 B17280.34;34265 B17280.5;36583 B17280.6;39095 B17280.35;41455 B17280.77;42030 B17280.7;42784 B17280.8;44178 B17280.37;45283 B17280.90;45555 B17280.13;46036 B17280.14;45555 B17280.39;46036 B17280.40;46598 B17280.15;46855 B17280.16;40029 B17280.41;42318 B17280.69;42644 B17280.21;43265 B17280.22;46213 B17280.43;46565 B17280.78;46770 B17280.23;47041 B17280.24;46629 B17280.45;47346 B17280.71;47428 B17280.29;47503 B17280.30;47428 B17280.47;47503 B17280.48;47551 B17280.31;47606 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-401299) 33554432, degreeTerms% "15121 1;15122 -1;36862 -1;37494 -1;39435 -2;41832 -2;45406 -1;46087 -1;40029 -2;42318 -2;42644 -2;43265 -2;46213 -2;46565 -2;46770 -2;47041 -2;46629 -1;47346 -1;47428 -2;47503 -2;47551 -1;47606 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15122 B17280.49;36862 B17280.50;37494 B17280.51;39435 B17280.17;41832 B17280.18;39435 B17280.52;41832 B17280.53;45406 B17280.19;46087 B17280.20;40029 B17280.41;42318 B17280.69;42644 B17280.21;43265 B17280.22;46213 B17280.43;46565 B17280.78;46770 B17280.23;47041 B17280.24;40029 B17280.54;42318 B17280.70;46213 B17280.25;46565 B17280.73;42644 B17280.56;43265 B17280.57;46770 B17280.27;47041 B17280.28;46629 B17280.45;47346 B17280.71;47428 B17280.29;47503 B17280.30;47428 B17280.47;47503 B17280.48;47551 B17280.31;47606 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1460343) 67108864, degreeTerms% "15126 1;15132 -1;27196 -1;30236 -1;34104 -1;36587 -1;34117 -1;36598 -1;41975 -1;42785 -1;39527 -1;41833 -1;42503 -1;43269 -1;45483 -1;46090 -1;46660 -1;47048 -1;39539 -1;41847 -1;45456 -1;46102 -1;42524 -1;43289 -1;46675 -1;47060 -1;46408 -1;47309 -1;47366 -1;47505 -1;47411 -1;47521 -1;47614 -1;47686 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15132 B17280.91;27196 B17280.92;30236 B17280.93;34104 B17280.94;36587 B17280.95;34117 B17280.96;36598 B17280.97;41975 B17280.98;42785 B17280.99;39527 B17280.100;41833 B17280.101;42503 B17280.102;43269 B17280.103;45483 B17280.104;46090 B17280.105;46660 B17280.106;47048 B17280.107;39539 B17280.108;41847 B17280.109;45456 B17280.110;46102 B17280.111;42524 B17280.112;43289 B17280.113;46675 B17280.114;47060 B17280.115;46408 B17280.116;47309 B17280.117;47366 B17280.118;47505 B17280.119;47411 B17280.120;47521 B17280.121;47614 B17280.122;47686 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-655855) 33554432, degreeTerms% "15126 1;15131 -1;27223 -1;30236 -1;34159 -1;36587 -1;34185 -1;36598 -1;42012 -1;42785 -1;39590 -1;41833 -1;42511 -1;43269 -1;45555 -1;46090 -1;46725 -1;47048 -1;39595 -1;41847 -1;45525 -1;46102 -1;42554 -1;43289 -1;46759 -1;47060 -1;46447 -1;47309 -1;47375 -1;47505 -1;47428 -1;47521 -1;47640 -1;47686 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15131 B17280.91;27223 B17280.124;30236 B17280.93;34159 B17280.125;36587 B17280.95;34185 B17280.126;36598 B17280.97;42012 B17280.127;42785 B17280.99;39590 B17280.128;41833 B17280.101;42511 B17280.129;43269 B17280.103;45555 B17280.130;46090 B17280.105;46725 B17280.131;47048 B17280.107;39595 B17280.132;41847 B17280.109;45525 B17280.133;46102 B17280.111;42554 B17280.134;43289 B17280.113;46759 B17280.135;47060 B17280.115;46447 B17280.136;47309 B17280.117;47375 B17280.137;47505 B17280.119;47428 B17280.138;47521 B17280.121;47640 B17280.139;47686 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1933119) 67108864, degreeTerms% "15126 1;15130 -1;30585 -1;34104 -1;34159 -1;36587 -1;37576 -1;41975 -1;42012 -1;42785 -1;37696 -1;42503 -1;42511 -1;43269 -1;42972 -1;46660 -1;46725 -1;47048 -1;40428 -1;45456 -1;45525 -1;46102 -1;42997 -1;46675 -1;46759 -1;47060 -1;43147 -1;47366 -1;47375 -1;47505 -1;43559 -1;47614 -1;47640 -1;47686 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15130 B17280.91;30585 B17280.140;34104 B17280.94;34159 B17280.125;36587 B17280.95;37576 B17280.141;41975 B17280.98;42012 B17280.127;42785 B17280.99;37696 B17280.142;42503 B17280.102;42511 B17280.129;43269 B17280.103;42972 B17280.143;46660 B17280.106;46725 B17280.131;47048 B17280.107;40428 B17280.144;45456 B17280.110;45525 B17280.133;46102 B17280.111;42997 B17280.145;46675 B17280.114;46759 B17280.135;47060 B17280.115;43147 B17280.146;47366 B17280.118;47375 B17280.137;47505 B17280.119;43559 B17280.147;47614 B17280.122;47640 B17280.139;47686 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-569631) 33554432, degreeTerms% "15126 1;15129 -1;30615 -1;34117 -1;34185 -1;36598 -1;37576 -1;41975 -1;42012 -1;42785 -1;40460 -1;45483 -1;45555 -1;46090 -1;42972 -1;46660 -1;46725 -1;47048 -1;37745 -1;42524 -1;42554 -1;43289 -1;42997 -1;46675 -1;46759 -1;47060 -1;43191 -1;47411 -1;47428 -1;47521 -1;43559 -1;47614 -1;47640 -1;47686 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15129 B17280.91;30615 B17280.148;34117 B17280.96;34185 B17280.126;36598 B17280.97;37576 B17280.141;41975 B17280.98;42012 B17280.127;42785 B17280.99;40460 B17280.149;45483 B17280.104;45555 B17280.130;46090 B17280.105;42972 B17280.143;46660 B17280.106;46725 B17280.131;47048 B17280.107;37745 B17280.150;42524 B17280.112;42554 B17280.134;43289 B17280.113;42997 B17280.145;46675 B17280.114;46759 B17280.135;47060 B17280.115;43191 B17280.151;47411 B17280.120;47428 B17280.138;47521 B17280.121;43559 B17280.147;47614 B17280.122;47640 B17280.139;47686 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1017607) 67108864, degreeTerms% "15126 1;15128 -1;36888 -1;39527 -1;39590 -1;41833 -1;37696 -1;42503 -1;42511 -1;43269 -1;40460 -1;45483 -1;45555 -1;46090 -1;42972 -1;46660 -1;46725 -1;47048 -1;40652 -1;46408 -1;46447 -1;47309 -1;43147 -1;47366 -1;47375 -1;47505 -1;43191 -1;47411 -1;47428 -1;47521 -1;43559 -1;47614 -1;47640 -1;47686 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15128 B17280.91;36888 B17280.152;39527 B17280.100;39590 B17280.128;41833 B17280.101;37696 B17280.142;42503 B17280.102;42511 B17280.129;43269 B17280.103;40460 B17280.149;45483 B17280.104;45555 B17280.130;46090 B17280.105;42972 B17280.143;46660 B17280.106;46725 B17280.131;47048 B17280.107;40652 B17280.153;46408 B17280.116;46447 B17280.136;47309 B17280.117;43147 B17280.146;47366 B17280.118;47375 B17280.137;47505 B17280.119;43191 B17280.151;47411 B17280.120;47428 B17280.138;47521 B17280.121;43559 B17280.147;47614 B17280.122;47640 B17280.139;47686 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1037615) 67108864, degreeTerms% "15126 1;15127 -1;36903 -1;39539 -1;39595 -1;41847 -1;40428 -1;45456 -1;45525 -1;46102 -1;37745 -1;42524 -1;42554 -1;43289 -1;42997 -1;46675 -1;46759 -1;47060 -1;40652 -1;46408 -1;46447 -1;47309 -1;43147 -1;47366 -1;47375 -1;47505 -1;43191 -1;47411 -1;47428 -1;47521 -1;43559 -1;47614 -1;47640 -1;47686 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15127 B17280.91;36903 B17280.154;39539 B17280.108;39595 B17280.132;41847 B17280.109;40428 B17280.144;45456 B17280.110;45525 B17280.133;46102 B17280.111;37745 B17280.150;42524 B17280.112;42554 B17280.134;43289 B17280.113;42997 B17280.145;46675 B17280.114;46759 B17280.135;47060 B17280.115;40652 B17280.153;46408 B17280.116;46447 B17280.136;47309 B17280.117;43147 B17280.146;47366 B17280.118;47375 B17280.137;47505 B17280.119;43191 B17280.151;47411 B17280.120;47428 B17280.138;47521 B17280.121;43559 B17280.147;47614 B17280.122;47640 B17280.139;47686 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (67985) 67108864, degreeTerms% "15133 1;15137 -1;27197 -1;30237 -1;34105 -2;36588 -2;41976 -1;42786 -1;39528 -2;41835 -2;42505 -2;43271 -2;45458 -2;46091 -2;46661 -2;47049 -2;46409 -1;47311 -1;47370 -2;47508 -2;47615 -1;47687 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15137 B17280.155;27197 B17280.92;30237 B17280.93;34105 B17280.94;36588 B17280.95;34105 B17280.96;36588 B17280.97;41976 B17280.98;42786 B17280.99;39528 B17280.100;41835 B17280.101;42505 B17280.102;43271 B17280.103;45458 B17280.104;46091 B17280.105;46661 B17280.106;47049 B17280.107;39528 B17280.108;41835 B17280.109;45458 B17280.110;46091 B17280.111;42505 B17280.112;43271 B17280.113;46661 B17280.114;47049 B17280.115;46409 B17280.116;47311 B17280.156;47370 B17280.118;47508 B17280.119;47370 B17280.120;47508 B17280.157;47615 B17280.122;47687 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-503993) 33554432, degreeTerms% "15133 1;15136 -1;27224 -1;30237 -1;34163 -2;36588 -2;42015 -1;42786 -1;39591 -2;41835 -2;42522 -2;43271 -2;45530 -2;46091 -2;46729 -2;47049 -2;46448 -1;47311 -1;47387 -2;47508 -2;47641 -1;47687 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15136 B17280.155;27224 B17280.124;30237 B17280.93;34163 B17280.125;36588 B17280.95;34163 B17280.126;36588 B17280.97;42015 B17280.127;42786 B17280.99;39591 B17280.128;41835 B17280.101;42522 B17280.129;43271 B17280.103;45530 B17280.130;46091 B17280.105;46729 B17280.131;47049 B17280.107;39591 B17280.132;41835 B17280.109;45530 B17280.133;46091 B17280.111;42522 B17280.158;43271 B17280.113;46729 B17280.135;47049 B17280.115;46448 B17280.136;47311 B17280.156;47387 B17280.137;47508 B17280.119;47387 B17280.159;47508 B17280.157;47641 B17280.139;47687 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-176159) 33554432, degreeTerms% "15133 1;15135 -1;30590 -1;34105 -1;34163 -1;36588 -1;37580 -1;41976 -1;42015 -1;42786 -1;37705 -1;42505 -1;42522 -1;43271 -1;42976 -2;46661 -2;46729 -2;47049 -2;40435 -1;45458 -1;45530 -1;46091 -1;43157 -1;47370 -1;47387 -1;47508 -1;43561 -1;47615 -1;47641 -1;47687 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15135 B17280.155;30590 B17280.140;34105 B17280.94;34163 B17280.125;36588 B17280.95;37580 B17280.141;41976 B17280.98;42015 B17280.127;42786 B17280.99;37705 B17280.142;42505 B17280.102;42522 B17280.129;43271 B17280.103;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B17280.107;40435 B17280.144;45458 B17280.110;45530 B17280.133;46091 B17280.111;42976 B17280.145;46661 B17280.114;46729 B17280.135;47049 B17280.115;43157 B17280.146;47370 B17280.118;47387 B17280.137;47508 B17280.119;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-176159) 33554432, degreeTerms% "15133 1;15135 -1;30590 -1;34105 -1;34163 -1;36588 -1;37580 -1;41976 -1;42015 -1;42786 -1;40435 -1;45458 -1;45530 -1;46091 -1;42976 -2;46661 -2;46729 -2;47049 -2;37705 -1;42505 -1;42522 -1;43271 -1;43157 -1;47370 -1;47387 -1;47508 -1;43561 -1;47615 -1;47641 -1;47687 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15135 B17280.155;30590 B17280.140;34105 B17280.94;34163 B17280.125;36588 B17280.95;37580 B17280.141;41976 B17280.98;42015 B17280.127;42786 B17280.99;37705 B17280.142;42505 B17280.102;42522 B17280.129;43271 B17280.103;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B17280.107;40435 B17280.144;45458 B17280.110;45530 B17280.133;46091 B17280.111;42976 B17280.145;46661 B17280.114;46729 B17280.135;47049 B17280.115;43157 B17280.146;47370 B17280.118;47387 B17280.137;47508 B17280.119;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-762103) 67108864, degreeTerms% "15133 1;15134 -1;36892 -1;39528 -1;39591 -1;41835 -1;37705 -1;42505 -1;42522 -1;43271 -1;40435 -1;45458 -1;45530 -1;46091 -1;42976 -1;46661 -1;46729 -1;47049 -1;40654 -1;46409 -1;46448 -1;47311 -1;43157 -2;47370 -2;47387 -2;47508 -2;43561 -1;47615 -1;47641 -1;47687 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15134 B17280.155;36892 B17280.152;39528 B17280.100;39591 B17280.128;41835 B17280.101;37705 B17280.142;42505 B17280.102;42522 B17280.129;43271 B17280.103;40435 B17280.149;45458 B17280.104;45530 B17280.130;46091 B17280.105;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B17280.107;40654 B17280.153;46409 B17280.116;46448 B17280.136;47311 B17280.156;43157 B17280.146;47370 B17280.118;47387 B17280.137;47508 B17280.119;43157 B17280.151;47370 B17280.120;47387 B17280.159;47508 B17280.157;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-762103) 67108864, degreeTerms% "15133 1;15134 -1;36892 -1;39528 -1;39591 -1;41835 -1;40435 -1;45458 -1;45530 -1;46091 -1;37705 -1;42505 -1;42522 -1;43271 -1;42976 -1;46661 -1;46729 -1;47049 -1;40654 -1;46409 -1;46448 -1;47311 -1;43157 -2;47370 -2;47387 -2;47508 -2;43561 -1;47615 -1;47641 -1;47687 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15134 B17280.155;36892 B17280.152;39528 B17280.100;39591 B17280.128;41835 B17280.101;37705 B17280.142;42505 B17280.102;42522 B17280.129;43271 B17280.103;40435 B17280.149;45458 B17280.104;45530 B17280.130;46091 B17280.105;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B17280.107;40654 B17280.153;46409 B17280.116;46448 B17280.136;47311 B17280.156;43157 B17280.146;47370 B17280.118;47387 B17280.137;47508 B17280.119;43157 B17280.151;47370 B17280.120;47387 B17280.159;47508 B17280.157;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-734781) 33554432, degreeTerms% "15138 1;15144 -1;27198 -1;30238 -1;34106 -1;36589 -1;34119 -1;36600 -1;41977 -1;42788 -1;39515 -1;41834 -1;42504 -1;43270 -1;45471 -1;46092 -1;46662 -1;47050 -1;39540 -1;41848 -1;45459 -1;46104 -1;42526 -1;43291 -1;46678 -1;47063 -1;46396 -1;47310 -1;47367 -1;47507 -1;47402 -1;47523 -1;47616 -1;47688 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15144 B17280.91;27198 B17280.92;30238 B17280.93;34106 B17280.94;36589 B17280.95;34119 B17280.96;36600 B17280.97;41977 B17280.98;42788 B17280.99;39515 B17280.100;41834 B17280.101;42504 B17280.102;43270 B17280.103;45471 B17280.104;46092 B17280.105;46662 B17280.106;47050 B17280.107;39540 B17280.108;41848 B17280.160;45459 B17280.110;46104 B17280.111;42526 B17280.112;43291 B17280.113;46678 B17280.114;47063 B17280.115;46396 B17280.116;47310 B17280.161;47367 B17280.118;47507 B17280.119;47402 B17280.120;47523 B17280.121;47616 B17280.122;47688 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-332111) 16777216, degreeTerms% "15138 1;15143 -1;27225 -1;30238 -1;34164 -1;36589 -1;34187 -1;36600 -1;42018 -1;42788 -1;39572 -1;41834 -1;42519 -1;43270 -1;45548 -1;46092 -1;46730 -1;47050 -1;39596 -1;41848 -1;45531 -1;46104 -1;42555 -1;43291 -1;46761 -1;47063 -1;46432 -1;47310 -1;47383 -1;47507 -1;47424 -1;47523 -1;47642 -1;47688 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15143 B17280.91;27225 B17280.124;30238 B17280.93;34164 B17280.125;36589 B17280.95;34187 B17280.126;36600 B17280.97;42018 B17280.127;42788 B17280.99;39572 B17280.128;41834 B17280.101;42519 B17280.129;43270 B17280.103;45548 B17280.130;46092 B17280.105;46730 B17280.131;47050 B17280.107;39596 B17280.132;41848 B17280.160;45531 B17280.133;46104 B17280.111;42555 B17280.134;43291 B17280.113;46761 B17280.135;47063 B17280.115;46432 B17280.136;47310 B17280.161;47383 B17280.137;47507 B17280.119;47424 B17280.138;47523 B17280.121;47642 B17280.139;47688 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1078935) 67108864, degreeTerms% "15138 1;15142 -1;30591 -1;34106 -1;34164 -1;36589 -1;37584 -1;41977 -1;42018 -1;42788 -1;37701 -1;42504 -1;42519 -1;43270 -1;42979 -1;46662 -1;46730 -1;47050 -1;40437 -1;45459 -1;45531 -1;46104 -1;43003 -1;46678 -1;46761 -1;47063 -1;43151 -1;47367 -1;47383 -1;47507 -1;43563 -1;47616 -1;47642 -1;47688 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15142 B17280.91;30591 B17280.140;34106 B17280.94;34164 B17280.125;36589 B17280.95;37584 B17280.141;41977 B17280.98;42018 B17280.127;42788 B17280.99;37701 B17280.142;42504 B17280.102;42519 B17280.129;43270 B17280.103;42979 B17280.143;46662 B17280.106;46730 B17280.131;47050 B17280.107;40437 B17280.144;45459 B17280.110;45531 B17280.133;46104 B17280.111;43003 B17280.145;46678 B17280.114;46761 B17280.135;47063 B17280.115;43151 B17280.146;47367 B17280.118;47383 B17280.137;47507 B17280.119;43563 B17280.147;47616 B17280.122;47642 B17280.139;47688 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1342319) 67108864, degreeTerms% "15138 1;15141 -1;30617 -1;34119 -1;34187 -1;36600 -1;37584 -1;41977 -1;42018 -1;42788 -1;40449 -1;45471 -1;45548 -1;46092 -1;42979 -1;46662 -1;46730 -1;47050 -1;37746 -1;42526 -1;42555 -1;43291 -1;43003 -1;46678 -1;46761 -1;47063 -1;43187 -1;47402 -1;47424 -1;47523 -1;43563 -1;47616 -1;47642 -1;47688 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15141 B17280.91;30617 B17280.148;34119 B17280.96;34187 B17280.126;36600 B17280.97;37584 B17280.141;41977 B17280.98;42018 B17280.127;42788 B17280.99;40449 B17280.149;45471 B17280.104;45548 B17280.130;46092 B17280.105;42979 B17280.143;46662 B17280.106;46730 B17280.131;47050 B17280.107;37746 B17280.150;42526 B17280.112;42555 B17280.134;43291 B17280.113;43003 B17280.145;46678 B17280.114;46761 B17280.135;47063 B17280.115;43187 B17280.151;47402 B17280.120;47424 B17280.138;47523 B17280.121;43563 B17280.147;47616 B17280.122;47642 B17280.139;47688 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1681269) 67108864, degreeTerms% "15138 1;15140 -1;36867 -1;39515 -1;39572 -1;41834 -1;37701 -1;42504 -1;42519 -1;43270 -1;40449 -1;45471 -1;45548 -1;46092 -1;42979 -1;46662 -1;46730 -1;47050 -1;40641 -1;46396 -1;46432 -1;47310 -1;43151 -1;47367 -1;47383 -1;47507 -1;43187 -1;47402 -1;47424 -1;47523 -1;43563 -1;47616 -1;47642 -1;47688 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15140 B17280.91;36867 B17280.152;39515 B17280.100;39572 B17280.128;41834 B17280.101;37701 B17280.142;42504 B17280.102;42519 B17280.129;43270 B17280.103;40449 B17280.149;45471 B17280.104;45548 B17280.130;46092 B17280.105;42979 B17280.143;46662 B17280.106;46730 B17280.131;47050 B17280.107;40641 B17280.153;46396 B17280.116;46432 B17280.136;47310 B17280.161;43151 B17280.146;47367 B17280.118;47383 B17280.137;47507 B17280.119;43187 B17280.151;47402 B17280.120;47424 B17280.138;47523 B17280.121;43563 B17280.147;47616 B17280.122;47642 B17280.139;47688 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-67271) 4194304, degreeTerms% "15138 1;15139 -1;36904 -1;39540 -1;39596 -1;41848 -1;40437 -1;45459 -1;45531 -1;46104 -1;37746 -1;42526 -1;42555 -1;43291 -1;43003 -1;46678 -1;46761 -1;47063 -1;40641 -1;46396 -1;46432 -1;47310 -1;43151 -1;47367 -1;47383 -1;47507 -1;43187 -1;47402 -1;47424 -1;47523 -1;43563 -1;47616 -1;47642 -1;47688 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15139 B17280.91;36904 B17280.154;39540 B17280.108;39596 B17280.132;41848 B17280.160;40437 B17280.144;45459 B17280.110;45531 B17280.133;46104 B17280.111;37746 B17280.150;42526 B17280.112;42555 B17280.134;43291 B17280.113;43003 B17280.145;46678 B17280.114;46761 B17280.135;47063 B17280.115;40641 B17280.153;46396 B17280.116;46432 B17280.136;47310 B17280.161;43151 B17280.146;47367 B17280.118;47383 B17280.137;47507 B17280.119;43187 B17280.151;47402 B17280.120;47424 B17280.138;47523 B17280.121;43563 B17280.147;47616 B17280.122;47642 B17280.139;47688 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1250609) 67108864, degreeTerms% "15145 1;15151 -1;27199 -1;30239 -1;34107 -1;36590 -1;34118 -1;36599 -1;41978 -1;42789 -1;39529 -1;41837 -1;42507 -1;43272 -1;45484 -1;46093 -1;46664 -1;47051 -1;39516 -1;41835 -1;45457 -1;46103 -1;42512 -1;43281 -1;46676 -1;47062 -1;46397 -1;47311 -1;47369 -1;47509 -1;47378 -1;47522 -1;47617 -1;47689 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15151 B17280.91;27199 B17280.92;30239 B17280.93;34107 B17280.94;36590 B17280.95;34118 B17280.96;36599 B17280.97;41978 B17280.98;42789 B17280.99;39529 B17280.100;41837 B17280.101;42507 B17280.102;43272 B17280.103;45484 B17280.104;46093 B17280.105;46664 B17280.106;47051 B17280.107;39516 B17280.108;41835 B17280.160;45457 B17280.110;46103 B17280.111;42512 B17280.112;43281 B17280.113;46676 B17280.114;47062 B17280.115;46397 B17280.162;47311 B17280.163;47369 B17280.118;47509 B17280.119;47378 B17280.120;47522 B17280.157;47617 B17280.122;47689 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-419697) 33554432, degreeTerms% "15145 1;15150 -1;27226 -1;30239 -1;34165 -1;36590 -1;34186 -1;36599 -1;42019 -1;42789 -1;39592 -1;41837 -1;42523 -1;43272 -1;45556 -1;46093 -1;46731 -1;47051 -1;39573 -1;41835 -1;45528 -1;46103 -1;42552 -1;43281 -1;46760 -1;47062 -1;46433 -1;47311 -1;47386 -1;47509 -1;47421 -1;47522 -1;47643 -1;47689 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15150 B17280.91;27226 B17280.124;30239 B17280.93;34165 B17280.125;36590 B17280.95;34186 B17280.126;36599 B17280.97;42019 B17280.127;42789 B17280.99;39592 B17280.128;41837 B17280.101;42523 B17280.129;43272 B17280.103;45556 B17280.130;46093 B17280.105;46731 B17280.131;47051 B17280.107;39573 B17280.132;41835 B17280.160;45528 B17280.133;46103 B17280.111;42552 B17280.134;43281 B17280.113;46760 B17280.135;47062 B17280.115;46433 B17280.164;47311 B17280.163;47386 B17280.137;47509 B17280.119;47421 B17280.138;47522 B17280.157;47643 B17280.139;47689 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-741657) 67108864, degreeTerms% "15145 1;15149 -1;30592 -1;34107 -1;34165 -1;36590 -1;37585 -1;41978 -1;42019 -1;42789 -1;37706 -1;42507 -1;42523 -1;43272 -1;42982 -1;46664 -1;46731 -1;47051 -1;40431 -1;45457 -1;45528 -1;46103 -1;43000 -1;46676 -1;46760 -1;47062 -1;43154 -1;47369 -1;47386 -1;47509 -1;43565 -1;47617 -1;47643 -1;47689 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15149 B17280.91;30592 B17280.140;34107 B17280.94;34165 B17280.125;36590 B17280.95;37585 B17280.141;41978 B17280.98;42019 B17280.127;42789 B17280.99;37706 B17280.142;42507 B17280.102;42523 B17280.129;43272 B17280.103;42982 B17280.143;46664 B17280.106;46731 B17280.131;47051 B17280.107;40431 B17280.144;45457 B17280.110;45528 B17280.133;46103 B17280.111;43000 B17280.145;46676 B17280.114;46760 B17280.135;47062 B17280.115;43154 B17280.146;47369 B17280.118;47386 B17280.137;47509 B17280.119;43565 B17280.147;47617 B17280.122;47643 B17280.139;47689 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-774293) 67108864, degreeTerms% "15145 1;15148 -1;30616 -1;34118 -1;34186 -1;36599 -1;37585 -1;41978 -1;42019 -1;42789 -1;40462 -1;45484 -1;45556 -1;46093 -1;42982 -1;46664 -1;46731 -1;47051 -1;37734 -1;42512 -1;42552 -1;43281 -1;43000 -1;46676 -1;46760 -1;47062 -1;43178 -1;47378 -1;47421 -1;47522 -1;43565 -1;47617 -1;47643 -1;47689 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15148 B17280.91;30616 B17280.148;34118 B17280.96;34186 B17280.126;36599 B17280.97;37585 B17280.141;41978 B17280.98;42019 B17280.127;42789 B17280.99;40462 B17280.149;45484 B17280.104;45556 B17280.130;46093 B17280.105;42982 B17280.143;46664 B17280.106;46731 B17280.131;47051 B17280.107;37734 B17280.150;42512 B17280.112;42552 B17280.134;43281 B17280.113;43000 B17280.145;46676 B17280.114;46760 B17280.135;47062 B17280.115;43178 B17280.151;47378 B17280.120;47421 B17280.138;47522 B17280.157;43565 B17280.147;47617 B17280.122;47643 B17280.139;47689 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1001375) 67108864, degreeTerms% "15145 1;15147 -1;36893 -1;39529 -1;39592 -1;41837 -1;37706 -1;42507 -1;42523 -1;43272 -1;40462 -1;45484 -1;45556 -1;46093 -1;42982 -1;46664 -1;46731 -1;47051 -1;40643 -1;46397 -1;46433 -1;47311 -1;43154 -1;47369 -1;47386 -1;47509 -1;43178 -1;47378 -1;47421 -1;47522 -1;43565 -1;47617 -1;47643 -1;47689 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15147 B17280.91;36893 B17280.152;39529 B17280.100;39592 B17280.128;41837 B17280.101;37706 B17280.142;42507 B17280.102;42523 B17280.129;43272 B17280.103;40462 B17280.149;45484 B17280.104;45556 B17280.130;46093 B17280.105;42982 B17280.143;46664 B17280.106;46731 B17280.131;47051 B17280.107;40643 B17280.165;46397 B17280.162;46433 B17280.164;47311 B17280.163;43154 B17280.146;47369 B17280.118;47386 B17280.137;47509 B17280.119;43178 B17280.151;47378 B17280.120;47421 B17280.138;47522 B17280.157;43565 B17280.147;47617 B17280.122;47643 B17280.139;47689 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-494127) 33554432, degreeTerms% "15145 1;15146 -1;36871 -1;39516 -1;39573 -1;41835 -1;40431 -1;45457 -1;45528 -1;46103 -1;37734 -1;42512 -1;42552 -1;43281 -1;43000 -1;46676 -1;46760 -1;47062 -1;40643 -1;46397 -1;46433 -1;47311 -1;43154 -1;47369 -1;47386 -1;47509 -1;43178 -1;47378 -1;47421 -1;47522 -1;43565 -1;47617 -1;47643 -1;47689 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15146 B17280.91;36871 B17280.154;39516 B17280.108;39573 B17280.132;41835 B17280.160;40431 B17280.144;45457 B17280.110;45528 B17280.133;46103 B17280.111;37734 B17280.150;42512 B17280.112;42552 B17280.134;43281 B17280.113;43000 B17280.145;46676 B17280.114;46760 B17280.135;47062 B17280.115;40643 B17280.165;46397 B17280.162;46433 B17280.164;47311 B17280.163;43154 B17280.146;47369 B17280.118;47386 B17280.137;47509 B17280.119;43178 B17280.151;47378 B17280.120;47421 B17280.138;47522 B17280.157;43565 B17280.147;47617 B17280.122;47643 B17280.139;47689 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-978179) 67108864, degreeTerms% "15152 1;15157 -1;27201 -1;30241 -1;34109 -1;36591 -1;34125 -1;36601 -1;41981 -1;42790 -1;39534 -1;41838 -1;42504 -1;43273 -1;45492 -1;46094 -1;46665 -1;47052 -1;39546 -1;41849 -1;45462 -1;46105 -1;42531 -1;43292 -1;46683 -1;47064 -1;46417 -1;47312 -1;47367 -1;47510 -1;47415 -1;47524 -1;47622 -1;47690 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15157 B17280.166;27201 B17280.92;30241 B17280.93;34109 B17280.94;36591 B17280.95;34125 B17280.96;36601 B17280.97;41981 B17280.98;42790 B17280.99;39534 B17280.100;41838 B17280.101;42504 B17280.167;43273 B17280.103;45492 B17280.104;46094 B17280.105;46665 B17280.106;47052 B17280.107;39546 B17280.108;41849 B17280.109;45462 B17280.110;46105 B17280.111;42531 B17280.112;43292 B17280.113;46683 B17280.114;47064 B17280.115;46417 B17280.116;47312 B17280.117;47367 B17280.168;47510 B17280.119;47415 B17280.120;47524 B17280.121;47622 B17280.122;47690 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-978179) 67108864, degreeTerms% "15152 1;15157 -1;27201 -1;30241 -1;34109 -1;36591 -1;34125 -1;36601 -1;41981 -1;42790 -1;39534 -1;41838 -1;42504 -1;43273 -1;45492 -1;46094 -1;46665 -1;47052 -1;39546 -1;41849 -1;45462 -1;46105 -1;42531 -1;43292 -1;46683 -1;47064 -1;46417 -1;47312 -1;47367 -1;47510 -1;47415 -1;47524 -1;47622 -1;47690 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1430071) 67108864, degreeTerms% "15152 1;15156 -1;30586 -1;34109 -2;36591 -1;37577 -1;41981 -2;42790 -1;37697 -1;42504 -2;43273 -1;42973 -1;46665 -2;47052 -1;40429 -1;45462 -2;46105 -1;42998 -1;46683 -2;47064 -1;43148 -1;47367 -2;47510 -1;43560 -1;47622 -2;47690 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15156 B17280.91;30586 B17280.140;34109 B17280.94;34109 B17280.125;36591 B17280.95;37577 B17280.141;41981 B17280.98;41981 B17280.127;42790 B17280.99;37697 B17280.142;42504 B17280.167;42504 B17280.129;43273 B17280.103;42973 B17280.143;46665 B17280.106;46665 B17280.131;47052 B17280.107;40429 B17280.144;45462 B17280.110;45462 B17280.133;46105 B17280.111;42998 B17280.145;46683 B17280.114;46683 B17280.135;47064 B17280.115;43148 B17280.146;47367 B17280.168;47367 B17280.137;47510 B17280.119;43560 B17280.147;47622 B17280.122;47622 B17280.139;47690 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-244451) 8388608, degreeTerms% "15152 1;15155 -1;30618 -1;34125 -2;36601 -1;37577 -1;41981 -2;42790 -1;40461 -1;45492 -2;46094 -1;42973 -1;46665 -2;47052 -1;37747 -1;42531 -2;43292 -1;42998 -1;46683 -2;47064 -1;43192 -1;47415 -2;47524 -1;43560 -1;47622 -2;47690 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15155 B17280.91;30618 B17280.148;34125 B17280.96;34125 B17280.126;36601 B17280.97;37577 B17280.141;41981 B17280.98;41981 B17280.127;42790 B17280.99;40461 B17280.149;45492 B17280.104;45492 B17280.130;46094 B17280.105;42973 B17280.143;46665 B17280.106;46665 B17280.131;47052 B17280.107;37747 B17280.150;42531 B17280.112;42531 B17280.134;43292 B17280.113;42998 B17280.145;46683 B17280.114;46683 B17280.135;47064 B17280.115;43192 B17280.151;47415 B17280.120;47415 B17280.138;47524 B17280.121;43560 B17280.147;47622 B17280.122;47622 B17280.139;47690 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1262331) 67108864, degreeTerms% "15152 1;15154 -1;36889 -1;39534 -2;41838 -1;37697 -1;42504 -2;43273 -1;40461 -1;45492 -2;46094 -1;42973 -1;46665 -2;47052 -1;40653 -1;46417 -2;47312 -1;43148 -1;47367 -2;47510 -1;43192 -1;47415 -2;47524 -1;43560 -1;47622 -2;47690 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15154 B17280.91;36889 B17280.152;39534 B17280.100;39534 B17280.128;41838 B17280.101;37697 B17280.142;42504 B17280.167;42504 B17280.129;43273 B17280.103;40461 B17280.149;45492 B17280.104;45492 B17280.130;46094 B17280.105;42973 B17280.143;46665 B17280.106;46665 B17280.131;47052 B17280.107;40653 B17280.153;46417 B17280.116;46417 B17280.136;47312 B17280.117;43148 B17280.146;47367 B17280.168;47367 B17280.137;47510 B17280.119;43192 B17280.151;47415 B17280.120;47415 B17280.138;47524 B17280.121;43560 B17280.147;47622 B17280.122;47622 B17280.139;47690 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1894169) 67108864, degreeTerms% "15152 1;15153 -1;36905 -1;39546 -2;41849 -1;40429 -1;45462 -2;46105 -1;37747 -1;42531 -2;43292 -1;42998 -1;46683 -2;47064 -1;40653 -1;46417 -2;47312 -1;43148 -1;47367 -2;47510 -1;43192 -1;47415 -2;47524 -1;43560 -1;47622 -2;47690 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15153 B17280.91;36905 B17280.154;39546 B17280.108;39546 B17280.132;41849 B17280.109;40429 B17280.144;45462 B17280.110;45462 B17280.133;46105 B17280.111;37747 B17280.150;42531 B17280.112;42531 B17280.134;43292 B17280.113;42998 B17280.145;46683 B17280.114;46683 B17280.135;47064 B17280.115;40653 B17280.153;46417 B17280.116;46417 B17280.136;47312 B17280.117;43148 B17280.146;47367 B17280.168;47367 B17280.137;47510 B17280.119;43192 B17280.151;47415 B17280.120;47415 B17280.138;47524 B17280.121;43560 B17280.147;47622 B17280.122;47622 B17280.139;47690 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-88155) 33554432, degreeTerms% "15158 1;15161 -1;27202 -1;30242 -1;34113 -1;36592 -2;34121 -1;41984 -1;42791 -1;39535 -1;41840 -2;42509 -1;43275 -2;45487 -1;46095 -2;46669 -1;47053 -2;39545 -1;45467 -1;42516 -1;46679 -1;46418 -1;47314 -1;47373 -1;47513 -2;47382 -1;47623 -1;47691 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15161 B17280.169;27202 B17280.92;30242 B17280.93;34113 B17280.94;36592 B17280.95;34121 B17280.96;36592 B17280.170;41984 B17280.98;42791 B17280.99;39535 B17280.100;41840 B17280.101;42509 B17280.102;43275 B17280.103;45487 B17280.104;46095 B17280.105;46669 B17280.106;47053 B17280.107;39545 B17280.108;41840 B17280.171;45467 B17280.110;46095 B17280.172;42516 B17280.173;43275 B17280.174;46679 B17280.114;47053 B17280.175;46418 B17280.116;47314 B17280.156;47373 B17280.118;47513 B17280.119;47382 B17280.176;47513 B17280.177;47623 B17280.122;47691 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-88155) 33554432, degreeTerms% "15158 1;15161 -1;27202 -1;30242 -1;34121 -1;36592 -2;34113 -1;41984 -1;42791 -1;39545 -1;41840 -2;42516 -1;43275 -2;45467 -1;46095 -2;46679 -1;47053 -2;39535 -1;45487 -1;42509 -1;46669 -1;46418 -1;47314 -1;47382 -1;47513 -2;47373 -1;47623 -1;47691 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15161 B17280.169;27202 B17280.92;30242 B17280.93;34113 B17280.94;36592 B17280.95;34121 B17280.96;36592 B17280.170;41984 B17280.98;42791 B17280.99;39535 B17280.100;41840 B17280.101;42509 B17280.102;43275 B17280.103;45487 B17280.104;46095 B17280.105;46669 B17280.106;47053 B17280.107;39545 B17280.108;41840 B17280.171;45467 B17280.110;46095 B17280.172;42516 B17280.173;43275 B17280.174;46679 B17280.114;47053 B17280.175;46418 B17280.116;47314 B17280.156;47373 B17280.118;47513 B17280.119;47382 B17280.176;47513 B17280.177;47623 B17280.122;47691 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-342879) 33554432, degreeTerms% "15158 1;15160 -1;30593 -1;34113 -1;34121 -1;36592 -1;37581 -1;41984 -2;42791 -1;37707 -1;42509 -1;42516 -1;43275 -1;42977 -2;46669 -2;46679 -2;47053 -2;40436 -1;45467 -1;45487 -1;46095 -1;43158 -1;47373 -1;47382 -1;47513 -1;43562 -1;47623 -2;47691 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15160 B17280.169;30593 B17280.140;34113 B17280.94;34121 B17280.125;36592 B17280.95;37581 B17280.141;41984 B17280.98;41984 B17280.178;42791 B17280.99;37707 B17280.142;42509 B17280.102;42516 B17280.129;43275 B17280.103;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B17280.107;40436 B17280.144;45467 B17280.110;45487 B17280.133;46095 B17280.172;42977 B17280.179;46679 B17280.114;46669 B17280.135;47053 B17280.175;43158 B17280.146;47373 B17280.118;47382 B17280.137;47513 B17280.119;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-342879) 33554432, degreeTerms% "15158 1;15160 -1;30593 -1;34121 -1;34113 -1;36592 -1;37581 -1;41984 -2;42791 -1;40436 -1;45487 -1;45467 -1;46095 -1;42977 -2;46669 -2;46679 -2;47053 -2;37707 -1;42516 -1;42509 -1;43275 -1;43158 -1;47382 -1;47373 -1;47513 -1;43562 -1;47623 -2;47691 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15160 B17280.169;30593 B17280.140;34113 B17280.94;34121 B17280.125;36592 B17280.95;37581 B17280.141;41984 B17280.98;41984 B17280.178;42791 B17280.99;37707 B17280.142;42509 B17280.102;42516 B17280.129;43275 B17280.103;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B17280.107;40436 B17280.144;45467 B17280.110;45487 B17280.133;46095 B17280.172;42977 B17280.179;46679 B17280.114;46669 B17280.135;47053 B17280.175;43158 B17280.146;47373 B17280.118;47382 B17280.137;47513 B17280.119;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-41341) 4194304, degreeTerms% "15158 1;15159 -1;36894 -1;39535 -1;39545 -1;41840 -1;37707 -1;42509 -1;42516 -1;43275 -1;40436 -1;45487 -1;45467 -1;46095 -1;42977 -1;46669 -1;46679 -1;47053 -1;40655 -1;46418 -2;47314 -1;43158 -2;47373 -2;47382 -2;47513 -2;43562 -1;47623 -2;47691 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15159 B17280.169;36894 B17280.152;39535 B17280.100;39545 B17280.128;41840 B17280.101;37707 B17280.142;42509 B17280.102;42516 B17280.129;43275 B17280.103;40436 B17280.181;45487 B17280.104;45467 B17280.130;46095 B17280.105;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B17280.107;40655 B17280.153;46418 B17280.116;46418 B17280.164;47314 B17280.156;43158 B17280.146;47373 B17280.118;47382 B17280.137;47513 B17280.119;43158 B17280.182;47382 B17280.176;47373 B17280.138;47513 B17280.177;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-41341) 4194304, degreeTerms% "15158 1;15159 -1;36894 -1;39545 -1;39535 -1;41840 -1;40436 -1;45467 -1;45487 -1;46095 -1;37707 -1;42516 -1;42509 -1;43275 -1;42977 -1;46679 -1;46669 -1;47053 -1;40655 -1;46418 -2;47314 -1;43158 -2;47373 -2;47382 -2;47513 -2;43562 -1;47623 -2;47691 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15159 B17280.169;36894 B17280.152;39535 B17280.100;39545 B17280.128;41840 B17280.101;37707 B17280.142;42509 B17280.102;42516 B17280.129;43275 B17280.103;40436 B17280.181;45487 B17280.104;45467 B17280.130;46095 B17280.105;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B17280.107;40655 B17280.153;46418 B17280.116;46418 B17280.164;47314 B17280.156;43158 B17280.146;47373 B17280.118;47382 B17280.137;47513 B17280.119;43158 B17280.182;47382 B17280.176;47373 B17280.138;47513 B17280.177;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-432009) 33554432, degreeTerms% "15162 1;15168 -1;27203 -1;30243 -1;34114 -1;36593 -1;34127 -1;36603 -1;41987 -1;42793 -1;39531 -1;41839 -1;42508 -1;43274 -1;45490 -1;46096 -1;46670 -1;47054 -1;39547 -1;41850 -1;45468 -1;46107 -1;42532 -1;43294 -1;46685 -1;47067 -1;46411 -1;47313 -1;47371 -1;47512 -1;47414 -1;47526 -1;47624 -1;47692 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15168 B17280.91;27203 B17280.92;30243 B17280.93;34114 B17280.94;36593 B17280.95;34127 B17280.96;36603 B17280.97;41987 B17280.98;42793 B17280.99;39531 B17280.100;41839 B17280.101;42508 B17280.102;43274 B17280.103;45490 B17280.104;46096 B17280.105;46670 B17280.106;47054 B17280.107;39547 B17280.108;41850 B17280.160;45468 B17280.110;46107 B17280.111;42532 B17280.112;43294 B17280.113;46685 B17280.114;47067 B17280.115;46411 B17280.116;47313 B17280.117;47371 B17280.118;47512 B17280.119;47414 B17280.120;47526 B17280.121;47624 B17280.122;47692 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-758809) 67108864, degreeTerms% "15162 1;15167 -1;27211 -1;30243 -1;34132 -1;36593 -1;34146 -1;36603 -1;41993 -1;42793 -1;39522 -1;41839 -1;42515 -1;43274 -1;45480 -1;46096 -1;46692 -1;47054 -1;39556 -1;41850 -1;45498 -1;46107 -1;42547 -1;43294 -1;46719 -1;47067 -1;46405 -1;47313 -1;47379 -1;47512 -1;47407 -1;47526 -1;47633 -1;47692 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15167 B17280.91;27211 B17280.124;30243 B17280.93;34132 B17280.125;36593 B17280.95;34146 B17280.126;36603 B17280.97;41993 B17280.127;42793 B17280.99;39522 B17280.128;41839 B17280.101;42515 B17280.183;43274 B17280.103;45480 B17280.130;46096 B17280.105;46692 B17280.131;47054 B17280.107;39556 B17280.132;41850 B17280.160;45498 B17280.133;46107 B17280.111;42547 B17280.134;43294 B17280.113;46719 B17280.135;47067 B17280.115;46405 B17280.136;47313 B17280.117;47379 B17280.184;47512 B17280.119;47407 B17280.138;47526 B17280.121;47633 B17280.139;47692 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1150463) 67108864, degreeTerms% "15162 1;15166 -1;30594 -1;34114 -1;34132 -1;36593 -1;37586 -1;41987 -1;41993 -1;42793 -1;37702 -1;42508 -1;42515 -1;43274 -1;42980 -1;46670 -1;46692 -1;47054 -1;40438 -1;45468 -1;45498 -1;46107 -1;43004 -1;46685 -1;46719 -1;47067 -1;43152 -1;47371 -1;47379 -1;47512 -1;43564 -1;47624 -1;47633 -1;47692 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15166 B17280.91;30594 B17280.140;34114 B17280.94;34132 B17280.125;36593 B17280.95;37586 B17280.141;41987 B17280.98;41993 B17280.127;42793 B17280.99;37702 B17280.142;42508 B17280.102;42515 B17280.183;43274 B17280.103;42980 B17280.143;46670 B17280.106;46692 B17280.131;47054 B17280.107;40438 B17280.144;45468 B17280.110;45498 B17280.133;46107 B17280.111;43004 B17280.145;46685 B17280.114;46719 B17280.135;47067 B17280.115;43152 B17280.146;47371 B17280.118;47379 B17280.184;47512 B17280.119;43564 B17280.147;47624 B17280.122;47633 B17280.139;47692 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1300223) 67108864, degreeTerms% "15162 1;15165 -1;30620 -1;34127 -1;34146 -1;36603 -1;37586 -1;41987 -1;41993 -1;42793 -1;40450 -1;45490 -1;45480 -1;46096 -1;42980 -1;46670 -1;46692 -1;47054 -1;37748 -1;42532 -1;42547 -1;43294 -1;43004 -1;46685 -1;46719 -1;47067 -1;43188 -1;47414 -1;47407 -1;47526 -1;43564 -1;47624 -1;47633 -1;47692 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15165 B17280.91;30620 B17280.148;34127 B17280.96;34146 B17280.126;36603 B17280.97;37586 B17280.141;41987 B17280.98;41993 B17280.127;42793 B17280.99;40450 B17280.181;45490 B17280.104;45480 B17280.130;46096 B17280.105;42980 B17280.143;46670 B17280.106;46692 B17280.131;47054 B17280.107;37748 B17280.150;42532 B17280.112;42547 B17280.134;43294 B17280.113;43004 B17280.145;46685 B17280.114;46719 B17280.135;47067 B17280.115;43188 B17280.182;47414 B17280.120;47407 B17280.138;47526 B17280.121;43564 B17280.147;47624 B17280.122;47633 B17280.139;47692 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1381051) 67108864, degreeTerms% "15162 1;15164 -1;36868 -1;39531 -1;39522 -1;41839 -1;37702 -1;42508 -1;42515 -1;43274 -1;40450 -1;45490 -1;45480 -1;46096 -1;42980 -1;46670 -1;46692 -1;47054 -1;40642 -1;46411 -1;46405 -1;47313 -1;43152 -1;47371 -1;47379 -1;47512 -1;43188 -1;47414 -1;47407 -1;47526 -1;43564 -1;47624 -1;47633 -1;47692 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15164 B17280.91;36868 B17280.185;39531 B17280.100;39522 B17280.128;41839 B17280.101;37702 B17280.142;42508 B17280.102;42515 B17280.183;43274 B17280.103;40450 B17280.181;45490 B17280.104;45480 B17280.130;46096 B17280.105;42980 B17280.143;46670 B17280.106;46692 B17280.131;47054 B17280.107;40642 B17280.186;46411 B17280.116;46405 B17280.136;47313 B17280.117;43152 B17280.146;47371 B17280.118;47379 B17280.184;47512 B17280.119;43188 B17280.182;47414 B17280.120;47407 B17280.138;47526 B17280.121;43564 B17280.147;47624 B17280.122;47633 B17280.139;47692 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1669547) 67108864, degreeTerms% "15162 1;15163 -1;36906 -1;39547 -1;39556 -1;41850 -1;40438 -1;45468 -1;45498 -1;46107 -1;37748 -1;42532 -1;42547 -1;43294 -1;43004 -1;46685 -1;46719 -1;47067 -1;40642 -1;46411 -1;46405 -1;47313 -1;43152 -1;47371 -1;47379 -1;47512 -1;43188 -1;47414 -1;47407 -1;47526 -1;43564 -1;47624 -1;47633 -1;47692 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15163 B17280.91;36906 B17280.154;39547 B17280.108;39556 B17280.132;41850 B17280.160;40438 B17280.144;45468 B17280.110;45498 B17280.133;46107 B17280.111;37748 B17280.150;42532 B17280.112;42547 B17280.134;43294 B17280.113;43004 B17280.145;46685 B17280.114;46719 B17280.135;47067 B17280.115;40642 B17280.186;46411 B17280.116;46405 B17280.136;47313 B17280.117;43152 B17280.146;47371 B17280.118;47379 B17280.184;47512 B17280.119;43188 B17280.182;47414 B17280.120;47407 B17280.138;47526 B17280.121;43564 B17280.147;47624 B17280.122;47633 B17280.139;47692 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-658263) 33554432, degreeTerms% "15169 1;15175 -1;27204 -1;30244 -1;34115 -1;36594 -1;34126 -1;36602 -1;41988 -1;42794 -1;39536 -1;41842 -1;42510 -1;43276 -1;45493 -1;46097 -1;46671 -1;47055 -1;39542 -1;41840 -1;45465 -1;46106 -1;42530 -1;43284 -1;46684 -1;47066 -1;46414 -1;47314 -1;47372 -1;47514 -1;47413 -1;47525 -1;47625 -1;47693 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15175 B17280.91;27204 B17280.92;30244 B17280.93;34115 B17280.94;36594 B17280.95;34126 B17280.96;36602 B17280.97;41988 B17280.98;42794 B17280.99;39536 B17280.100;41842 B17280.101;42510 B17280.102;43276 B17280.103;45493 B17280.104;46097 B17280.105;46671 B17280.106;47055 B17280.107;39542 B17280.108;41840 B17280.187;45465 B17280.110;46106 B17280.111;42530 B17280.112;43284 B17280.174;46684 B17280.114;47066 B17280.115;46414 B17280.116;47314 B17280.117;47372 B17280.118;47514 B17280.119;47413 B17280.120;47525 B17280.121;47625 B17280.122;47693 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-441631) 16777216, degreeTerms% "15169 1;15174 -1;27212 -1;30244 -1;34142 -1;36594 -1;34136 -1;36602 -1;41996 -1;42794 -1;39555 -1;41842 -1;42517 -1;43276 -1;45503 -1;46097 -1;46715 -1;47055 -1;39523 -1;41840 -1;45475 -1;46106 -1;42520 -1;43284 -1;46696 -1;47066 -1;46406 -1;47314 -1;47380 -1;47514 -1;47385 -1;47525 -1;47634 -1;47693 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15174 B17280.91;27212 B17280.188;30244 B17280.93;34142 B17280.125;36594 B17280.95;34136 B17280.126;36602 B17280.97;41996 B17280.178;42794 B17280.99;39555 B17280.128;41842 B17280.101;42517 B17280.129;43276 B17280.103;45503 B17280.130;46097 B17280.105;46715 B17280.131;47055 B17280.107;39523 B17280.132;41840 B17280.187;45475 B17280.133;46106 B17280.111;42520 B17280.134;43284 B17280.174;46696 B17280.135;47066 B17280.115;46406 B17280.164;47314 B17280.117;47380 B17280.137;47514 B17280.119;47385 B17280.138;47525 B17280.121;47634 B17280.180;47693 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-94249) 4194304, degreeTerms% "15169 1;15173 -1;30595 -1;34115 -1;34142 -1;36594 -1;37587 -1;41988 -1;41996 -1;42794 -1;37708 -1;42510 -1;42517 -1;43276 -1;42983 -1;46671 -1;46715 -1;47055 -1;40432 -1;45465 -1;45475 -1;46106 -1;43001 -1;46684 -1;46696 -1;47066 -1;43155 -1;47372 -1;47380 -1;47514 -1;43566 -1;47625 -1;47634 -1;47693 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15173 B17280.91;30595 B17280.140;34115 B17280.94;34142 B17280.125;36594 B17280.95;37587 B17280.141;41988 B17280.98;41996 B17280.178;42794 B17280.99;37708 B17280.142;42510 B17280.102;42517 B17280.129;43276 B17280.103;42983 B17280.143;46671 B17280.106;46715 B17280.131;47055 B17280.107;40432 B17280.144;45465 B17280.110;45475 B17280.133;46106 B17280.111;43001 B17280.145;46684 B17280.114;46696 B17280.135;47066 B17280.115;43155 B17280.146;47372 B17280.118;47380 B17280.137;47514 B17280.119;43566 B17280.147;47625 B17280.122;47634 B17280.180;47693 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1601963) 67108864, degreeTerms% "15169 1;15172 -1;30619 -1;34126 -1;34136 -1;36602 -1;37587 -1;41988 -1;41996 -1;42794 -1;40463 -1;45493 -1;45503 -1;46097 -1;42983 -1;46671 -1;46715 -1;47055 -1;37736 -1;42530 -1;42520 -1;43284 -1;43001 -1;46684 -1;46696 -1;47066 -1;43179 -1;47413 -1;47385 -1;47525 -1;43566 -1;47625 -1;47634 -1;47693 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15172 B17280.91;30619 B17280.148;34126 B17280.96;34136 B17280.126;36602 B17280.97;37587 B17280.141;41988 B17280.98;41996 B17280.178;42794 B17280.99;40463 B17280.149;45493 B17280.104;45503 B17280.130;46097 B17280.105;42983 B17280.143;46671 B17280.106;46715 B17280.131;47055 B17280.107;37736 B17280.189;42530 B17280.112;42520 B17280.134;43284 B17280.174;43001 B17280.145;46684 B17280.114;46696 B17280.135;47066 B17280.115;43179 B17280.182;47413 B17280.120;47385 B17280.138;47525 B17280.121;43566 B17280.147;47625 B17280.122;47634 B17280.180;47693 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-225901) 16777216, degreeTerms% "15169 1;15171 -1;36895 -1;39536 -1;39555 -1;41842 -1;37708 -1;42510 -1;42517 -1;43276 -1;40463 -1;45493 -1;45503 -1;46097 -1;42983 -1;46671 -1;46715 -1;47055 -1;40644 -1;46414 -1;46406 -1;47314 -1;43155 -1;47372 -1;47380 -1;47514 -1;43179 -1;47413 -1;47385 -1;47525 -1;43566 -1;47625 -1;47634 -1;47693 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15171 B17280.91;36895 B17280.152;39536 B17280.100;39555 B17280.128;41842 B17280.101;37708 B17280.142;42510 B17280.102;42517 B17280.129;43276 B17280.103;40463 B17280.149;45493 B17280.104;45503 B17280.130;46097 B17280.105;42983 B17280.143;46671 B17280.106;46715 B17280.131;47055 B17280.107;40644 B17280.190;46414 B17280.116;46406 B17280.164;47314 B17280.117;43155 B17280.146;47372 B17280.118;47380 B17280.137;47514 B17280.119;43179 B17280.182;47413 B17280.120;47385 B17280.138;47525 B17280.121;43566 B17280.147;47625 B17280.122;47634 B17280.180;47693 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-909871) 67108864, degreeTerms% "15169 1;15170 -1;36873 -1;39542 -1;39523 -1;41840 -1;40432 -1;45465 -1;45475 -1;46106 -1;37736 -1;42530 -1;42520 -1;43284 -1;43001 -1;46684 -1;46696 -1;47066 -1;40644 -1;46414 -1;46406 -1;47314 -1;43155 -1;47372 -1;47380 -1;47514 -1;43179 -1;47413 -1;47385 -1;47525 -1;43566 -1;47625 -1;47634 -1;47693 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15170 B17280.91;36873 B17280.191;39542 B17280.108;39523 B17280.132;41840 B17280.187;40432 B17280.144;45465 B17280.110;45475 B17280.133;46106 B17280.111;37736 B17280.189;42530 B17280.112;42520 B17280.134;43284 B17280.174;43001 B17280.145;46684 B17280.114;46696 B17280.135;47066 B17280.115;40644 B17280.190;46414 B17280.116;46406 B17280.164;47314 B17280.117;43155 B17280.146;47372 B17280.118;47380 B17280.137;47514 B17280.119;43179 B17280.182;47413 B17280.120;47385 B17280.138;47525 B17280.121;43566 B17280.147;47625 B17280.122;47634 B17280.180;47693 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-256845) 16777216, degreeTerms% "15176 1;15182 -1;27205 -1;30246 -1;34110 -1;36595 -1;34122 -1;36604 -1;41980 -1;42795 -1;39537 -1;41843 -1;42505 -1;43277 -1;45488 -1;46098 -1;46666 -1;47056 -1;39548 -1;41851 -1;45463 -1;46108 -1;42527 -1;43295 -1;46680 -1;47068 -1;46419 -1;47315 -1;47370 -1;47516 -1;47412 -1;47530 -1;47626 -1;47694 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15182 B17280.91;27205 B17280.92;30246 B17280.93;34110 B17280.94;36595 B17280.95;34122 B17280.96;36604 B17280.97;41980 B17280.98;42795 B17280.99;39537 B17280.100;41843 B17280.101;42505 B17280.167;43277 B17280.103;45488 B17280.104;46098 B17280.105;46666 B17280.106;47056 B17280.107;39548 B17280.108;41851 B17280.109;45463 B17280.110;46108 B17280.111;42527 B17280.112;43295 B17280.113;46680 B17280.114;47068 B17280.115;46419 B17280.116;47315 B17280.156;47370 B17280.168;47516 B17280.119;47412 B17280.120;47530 B17280.121;47626 B17280.122;47694 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1550581) 67108864, degreeTerms% "15176 1;15181 -1;27227 -1;30246 -1;34160 -1;36595 -1;34170 -1;36604 -1;42008 -1;42795 -1;39593 -1;41843 -1;42512 -1;43277 -1;45537 -1;46098 -1;46726 -1;47056 -1;39597 -1;41851 -1;45526 -1;46108 -1;42533 -1;43295 -1;46738 -1;47068 -1;46449 -1;47315 -1;47378 -1;47516 -1;47417 -1;47530 -1;47644 -1;47694 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15181 B17280.91;27227 B17280.124;30246 B17280.93;34160 B17280.125;36595 B17280.95;34170 B17280.126;36604 B17280.97;42008 B17280.127;42795 B17280.99;39593 B17280.128;41843 B17280.101;42512 B17280.129;43277 B17280.103;45537 B17280.130;46098 B17280.105;46726 B17280.131;47056 B17280.107;39597 B17280.132;41851 B17280.109;45526 B17280.133;46108 B17280.111;42533 B17280.158;43295 B17280.113;46738 B17280.135;47068 B17280.115;46449 B17280.136;47315 B17280.156;47378 B17280.137;47516 B17280.119;47417 B17280.159;47530 B17280.121;47644 B17280.139;47694 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-514077) 33554432, degreeTerms% "15176 1;15180 -1;30587 -1;34110 -1;34160 -1;36595 -1;37572 -1;41980 -1;42008 -1;42795 -1;37698 -1;42505 -1;42512 -1;43277 -1;42955 -1;46666 -1;46726 -1;47056 -1;40421 -1;45463 -1;45526 -1;46108 -1;42958 -1;46680 -1;46738 -1;47068 -1;43139 -1;47370 -1;47378 -1;47516 -1;43551 -1;47626 -1;47644 -1;47694 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15180 B17280.91;30587 B17280.140;34110 B17280.94;34160 B17280.125;36595 B17280.95;37572 B17280.141;41980 B17280.98;42008 B17280.127;42795 B17280.99;37698 B17280.142;42505 B17280.167;42512 B17280.129;43277 B17280.103;42955 B17280.143;46666 B17280.106;46726 B17280.131;47056 B17280.107;40421 B17280.144;45463 B17280.110;45526 B17280.133;46108 B17280.111;42958 B17280.145;46680 B17280.114;46738 B17280.135;47068 B17280.115;43139 B17280.146;47370 B17280.168;47378 B17280.137;47516 B17280.119;43551 B17280.147;47626 B17280.122;47644 B17280.139;47694 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-326393) 33554432, degreeTerms% "15176 1;15179 -1;30600 -1;34122 -1;34170 -1;36604 -1;37572 -1;41980 -1;42008 -1;42795 -1;40426 -1;45488 -1;45537 -1;46098 -1;42955 -1;46666 -1;46726 -1;47056 -1;37715 -1;42527 -1;42533 -1;43295 -1;42958 -1;46680 -1;46738 -1;47068 -1;43146 -1;47412 -1;47417 -1;47530 -1;43551 -1;47626 -1;47644 -1;47694 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15179 B17280.91;30600 B17280.148;34122 B17280.96;34170 B17280.126;36604 B17280.97;37572 B17280.141;41980 B17280.98;42008 B17280.127;42795 B17280.99;40426 B17280.149;45488 B17280.104;45537 B17280.130;46098 B17280.105;42955 B17280.143;46666 B17280.106;46726 B17280.131;47056 B17280.107;37715 B17280.150;42527 B17280.112;42533 B17280.158;43295 B17280.113;42958 B17280.145;46680 B17280.114;46738 B17280.135;47068 B17280.115;43146 B17280.151;47412 B17280.120;47417 B17280.159;47530 B17280.121;43551 B17280.147;47626 B17280.122;47644 B17280.139;47694 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17392
end
end
