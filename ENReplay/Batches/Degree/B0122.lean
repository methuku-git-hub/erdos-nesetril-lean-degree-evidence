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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07680
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import ENReplay.Keys.P013
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-727643) 33554432, degreeTerms% "06735 1;06736 -1;25074 -1;25258 -1;25447 -1;25511 -1;28687 -2;28819 -2;29384 -2;29540 -2;31529 -1;31567 -1;31913 -1;31958 -1;32347 -1;32395 -1;32870 -1;32928 -1;33547 -2;33625 -2;34058 -2;34149 -2;34409 -1;34447 -1;34509 -1;34581 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06736 B07680.17;25074 B07680.80;25258 B07680.34;25447 B07680.58;25511 B07680.35;28687 B07680.70;28819 B07680.36;29384 B07680.59;29540 B07680.37;28687 B07680.76;28819 B07680.38;29384 B07680.60;29540 B07680.39;31529 B07680.105;31567 B07680.40;31913 B07680.104;31958 B07680.41;32347 B07680.79;32395 B07680.42;32870 B07680.62;32928 B07680.43;33547 B07680.72;33625 B07680.44;34058 B07680.63;34149 B07680.45;33547 B07680.77;33625 B07680.46;34058 B07680.64;34149 B07680.47;34409 B07680.73;34447 B07680.48;34509 B07680.65;34581 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (248379) 16777216, degreeTerms% "06741 1;06746 -1;16629 -1;17406 -1;18770 -2;19826 -2;23100 -1;23435 -1;22380 -1;24421 -1;26354 -2;27218 -2;30686 -1;31215 -1;25238 -1;25499 -1;28805 -2;29524 -2;31568 -1;31959 -1;32396 -1;32929 -1;33626 -2;34150 -2;34448 -1;34582 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06746 B07680.17;16629 B07680.18;17406 B07680.19;18770 B07680.20;19826 B07680.21;18770 B07680.22;19826 B07680.23;23100 B07680.24;23435 B07680.25;22380 B07680.26;24421 B07680.103;26354 B07680.28;27218 B07680.29;26354 B07680.30;27218 B07680.99;30686 B07680.32;31215 B07680.33;25238 B07680.34;25499 B07680.35;28805 B07680.36;29524 B07680.37;28805 B07680.38;29524 B07680.39;31568 B07680.40;31959 B07680.41;32396 B07680.42;32929 B07680.43;33626 B07680.44;34150 B07680.45;33626 B07680.46;34150 B07680.47;34448 B07680.48;34582 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3465995) 67108864, degreeTerms% "06741 1;06745 -1;17250 -1;17406 -1;19632 -2;19826 -2;23346 -1;23435 -1;24342 -1;24421 -1;27082 -2;27218 -2;31165 -1;31215 -1;25438 -1;25499 -1;29368 -2;29524 -2;31906 -1;31959 -1;32871 -1;32929 -1;34059 -2;34150 -2;34510 -1;34582 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06745 B07680.17;17250 B07680.50;17406 B07680.19;19632 B07680.51;19826 B07680.21;19632 B07680.52;19826 B07680.23;23346 B07680.53;23435 B07680.25;24342 B07680.54;24421 B07680.103;27082 B07680.55;27218 B07680.29;27082 B07680.56;27218 B07680.99;31165 B07680.57;31215 B07680.33;25438 B07680.58;25499 B07680.35;29368 B07680.59;29524 B07680.37;29368 B07680.60;29524 B07680.39;31906 B07680.61;31959 B07680.41;32871 B07680.62;32929 B07680.43;34059 B07680.63;34150 B07680.45;34059 B07680.64;34150 B07680.47;34510 B07680.65;34582 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (67671) 8388608, degreeTerms% "06741 1;06744 -1;18491 -1;18770 -1;19632 -1;19826 -1;22825 -1;23100 -1;23346 -1;23435 -1;26133 -1;26354 -1;27082 -1;27218 -1;30644 -1;30686 -1;31165 -1;31215 -1;28673 -1;28805 -1;29368 -1;29524 -1;31523 -1;31568 -1;31906 -1;31959 -1;33548 -1;33626 -1;34059 -1;34150 -1;34410 -1;34448 -1;34510 -1;34582 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06744 B07680.100;18491 B07680.66;18770 B07680.20;19632 B07680.51;19826 B07680.21;22825 B07680.67;23100 B07680.24;23346 B07680.53;23435 B07680.25;26133 B07680.68;26354 B07680.28;27082 B07680.55;27218 B07680.29;30644 B07680.69;30686 B07680.32;31165 B07680.57;31215 B07680.33;28673 B07680.70;28805 B07680.36;29368 B07680.59;29524 B07680.37;31523 B07680.71;31568 B07680.40;31906 B07680.61;31959 B07680.41;33548 B07680.72;33626 B07680.44;34059 B07680.63;34150 B07680.45;34410 B07680.73;34448 B07680.48;34510 B07680.65;34582 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (67671) 8388608, degreeTerms% "06741 1;06744 -1;18491 -1;18770 -1;19632 -1;19826 -1;22825 -1;23100 -1;23346 -1;23435 -1;26133 -1;26354 -1;27082 -1;27218 -1;30644 -1;30686 -1;31165 -1;31215 -1;28673 -1;28805 -1;29368 -1;29524 -1;31523 -1;31568 -1;31906 -1;31959 -1;33548 -1;33626 -1;34059 -1;34150 -1;34410 -1;34448 -1;34510 -1;34582 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-404333) 8388608, degreeTerms% "06741 1;06743 -1;21942 -1;22380 -1;24342 -1;24421 -1;26133 -2;26354 -2;27082 -2;27218 -2;30644 -1;30686 -1;31165 -1;31215 -1;32348 -1;32396 -1;32871 -1;32929 -1;33548 -2;33626 -2;34059 -2;34150 -2;34410 -1;34448 -1;34510 -1;34582 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06743 B07680.17;21942 B07680.78;22380 B07680.26;24342 B07680.54;24421 B07680.103;26133 B07680.68;26354 B07680.28;27082 B07680.55;27218 B07680.29;26133 B07680.75;26354 B07680.30;27082 B07680.56;27218 B07680.99;30644 B07680.69;30686 B07680.32;31165 B07680.57;31215 B07680.33;32348 B07680.79;32396 B07680.42;32871 B07680.62;32929 B07680.43;33548 B07680.72;33626 B07680.44;34059 B07680.63;34150 B07680.45;33548 B07680.77;33626 B07680.46;34059 B07680.64;34150 B07680.47;34410 B07680.73;34448 B07680.48;34510 B07680.65;34582 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4408891) 67108864, degreeTerms% "06741 1;06742 -1;25055 -1;25238 -1;25438 -1;25499 -1;28673 -2;28805 -2;29368 -2;29524 -2;31523 -1;31568 -1;31906 -1;31959 -1;32348 -1;32396 -1;32871 -1;32929 -1;33548 -2;33626 -2;34059 -2;34150 -2;34410 -1;34448 -1;34510 -1;34582 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06742 B07680.17;25055 B07680.80;25238 B07680.34;25438 B07680.58;25499 B07680.35;28673 B07680.70;28805 B07680.36;29368 B07680.59;29524 B07680.37;28673 B07680.76;28805 B07680.38;29368 B07680.60;29524 B07680.39;31523 B07680.71;31568 B07680.40;31906 B07680.61;31959 B07680.41;32348 B07680.79;32396 B07680.42;32871 B07680.62;32929 B07680.43;33548 B07680.72;33626 B07680.44;34059 B07680.63;34150 B07680.45;33548 B07680.77;33626 B07680.46;34059 B07680.64;34150 B07680.47;34410 B07680.73;34448 B07680.48;34510 B07680.65;34582 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-149515) 16777216, degreeTerms% "06747 1;06753 -1;16631 -1;17407 -1;18771 -1;19827 -1;18774 -1;19828 -1;23101 -1;23436 -1;22383 -1;24422 -1;26355 -1;27219 -1;26359 -1;27220 -1;30689 -1;31219 -1;25242 -1;25502 -1;28807 -1;29527 -1;28808 -1;29528 -1;31571 -1;31963 -1;32399 -1;32933 -1;33630 -1;34155 -1;33631 -1;34156 -1;34450 -1;34583 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06753 B07680.17;16631 B07680.18;17407 B07680.19;18771 B07680.20;19827 B07680.21;18774 B07680.22;19828 B07680.23;23101 B07680.24;23436 B07680.25;22383 B07680.26;24422 B07680.27;26355 B07680.28;27219 B07680.29;26359 B07680.30;27220 B07680.31;30689 B07680.32;31219 B07680.33;25242 B07680.34;25502 B07680.35;28807 B07680.36;29527 B07680.37;28808 B07680.38;29528 B07680.39;31571 B07680.40;31963 B07680.41;32399 B07680.42;32933 B07680.43;33630 B07680.44;34155 B07680.45;33631 B07680.46;34156 B07680.47;34450 B07680.48;34583 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-828905) 67108864, degreeTerms% "06747 1;06752 -1;17243 -1;17407 -1;19633 -1;19827 -1;19634 -1;19828 -1;23347 -1;23436 -1;24344 -1;24422 -1;27083 -1;27219 -1;27086 -1;27220 -1;31167 -1;31219 -1;25432 -1;25502 -1;29371 -1;29527 -1;29372 -1;29528 -1;31909 -1;31963 -1;32875 -1;32933 -1;34064 -1;34155 -1;34065 -1;34156 -1;34511 -1;34583 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06752 B07680.17;17243 B07680.117;17407 B07680.19;19633 B07680.51;19827 B07680.21;19634 B07680.52;19828 B07680.23;23347 B07680.53;23436 B07680.25;24344 B07680.54;24422 B07680.27;27083 B07680.55;27219 B07680.29;27086 B07680.56;27220 B07680.31;31167 B07680.57;31219 B07680.33;25432 B07680.118;25502 B07680.35;29371 B07680.59;29527 B07680.37;29372 B07680.60;29528 B07680.39;31909 B07680.61;31963 B07680.41;32875 B07680.62;32933 B07680.43;34064 B07680.63;34155 B07680.45;34065 B07680.64;34156 B07680.47;34511 B07680.65;34583 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1357463) 33554432, degreeTerms% "06747 1;06751 -1;18492 -1;18771 -1;19633 -1;19827 -1;22826 -1;23101 -1;23347 -1;23436 -1;26134 -1;26355 -1;27083 -1;27219 -1;30645 -1;30689 -1;31167 -1;31219 -1;28675 -1;28807 -1;29371 -1;29527 -1;31525 -1;31571 -1;31909 -1;31963 -1;33552 -1;33630 -1;34064 -1;34155 -1;34412 -1;34450 -1;34511 -1;34583 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06751 B07680.17;18492 B07680.66;18771 B07680.20;19633 B07680.51;19827 B07680.21;22826 B07680.67;23101 B07680.24;23347 B07680.53;23436 B07680.25;26134 B07680.68;26355 B07680.28;27083 B07680.55;27219 B07680.29;30645 B07680.69;30689 B07680.32;31167 B07680.57;31219 B07680.33;28675 B07680.70;28807 B07680.36;29371 B07680.59;29527 B07680.37;31525 B07680.71;31571 B07680.40;31909 B07680.61;31963 B07680.41;33552 B07680.72;33630 B07680.44;34064 B07680.63;34155 B07680.45;34412 B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (115237) 67108864, degreeTerms% "06747 1;06750 -1;18495 -1;18774 -1;19634 -1;19828 -1;22826 -1;23101 -1;23347 -1;23436 -1;26138 -1;26359 -1;27086 -1;27220 -1;30645 -1;30689 -1;31167 -1;31219 -1;28676 -1;28808 -1;29372 -1;29528 -1;31525 -1;31571 -1;31909 -1;31963 -1;33553 -1;33631 -1;34065 -1;34156 -1;34412 -1;34450 -1;34511 -1;34583 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06750 B07680.17;18495 B07680.74;18774 B07680.22;19634 B07680.52;19828 B07680.23;22826 B07680.67;23101 B07680.24;23347 B07680.53;23436 B07680.25;26138 B07680.75;26359 B07680.30;27086 B07680.56;27220 B07680.31;30645 B07680.69;30689 B07680.32;31167 B07680.57;31219 B07680.33;28676 B07680.76;28808 B07680.38;29372 B07680.60;29528 B07680.39;31525 B07680.71;31571 B07680.40;31909 B07680.61;31963 B07680.41;33553 B07680.77;33631 B07680.46;34065 B07680.64;34156 B07680.47;34412 B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-299175) 16777216, degreeTerms% "06747 1;06749 -1;21945 -1;22383 -1;24344 -1;24422 -1;26134 -1;26355 -1;27083 -1;27219 -1;26138 -1;26359 -1;27086 -1;27220 -1;30645 -1;30689 -1;31167 -1;31219 -1;32351 -1;32399 -1;32875 -1;32933 -1;33552 -1;33630 -1;34064 -1;34155 -1;33553 -1;33631 -1;34065 -1;34156 -1;34412 -1;34450 -1;34511 -1;34583 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06749 B07680.17;21945 B07680.78;22383 B07680.26;24344 B07680.54;24422 B07680.27;26134 B07680.68;26355 B07680.28;27083 B07680.55;27219 B07680.29;26138 B07680.75;26359 B07680.30;27086 B07680.56;27220 B07680.31;30645 B07680.69;30689 B07680.32;31167 B07680.57;31219 B07680.33;32351 B07680.79;32399 B07680.42;32875 B07680.62;32933 B07680.43;33552 B07680.72;33630 B07680.44;34064 B07680.63;34155 B07680.45;33553 B07680.77;33631 B07680.46;34065 B07680.64;34156 B07680.47;34412 B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3274877) 67108864, degreeTerms% "06747 1;06748 -1;25058 -1;25242 -1;25432 -1;25502 -1;28675 -1;28807 -1;29371 -1;29527 -1;28676 -1;28808 -1;29372 -1;29528 -1;31525 -1;31571 -1;31909 -1;31963 -1;32351 -1;32399 -1;32875 -1;32933 -1;33552 -1;33630 -1;34064 -1;34155 -1;33553 -1;33631 -1;34065 -1;34156 -1;34412 -1;34450 -1;34511 -1;34583 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06748 B07680.17;25058 B07680.80;25242 B07680.34;25432 B07680.118;25502 B07680.35;28675 B07680.70;28807 B07680.36;29371 B07680.59;29527 B07680.37;28676 B07680.76;28808 B07680.38;29372 B07680.60;29528 B07680.39;31525 B07680.71;31571 B07680.40;31909 B07680.61;31963 B07680.41;32351 B07680.79;32399 B07680.42;32875 B07680.62;32933 B07680.43;33552 B07680.72;33630 B07680.44;34064 B07680.63;34155 B07680.45;33553 B07680.77;33631 B07680.46;34065 B07680.64;34156 B07680.47;34412 B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (128715) 16777216, degreeTerms% "06754 1;06759 -1;16632 -1;17408 -1;18775 -2;19829 -2;23102 -1;23437 -1;22381 -1;24422 -1;26358 -2;27220 -2;30690 -1;31220 -1;25243 -1;25503 -1;28809 -2;29529 -2;31572 -1;31964 -1;32400 -1;32934 -1;33632 -2;34157 -2;34451 -1;34584 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06759 B07680.17;16632 B07680.18;17408 B07680.19;18775 B07680.20;19829 B07680.21;18775 B07680.22;19829 B07680.23;23102 B07680.24;23437 B07680.25;22381 B07680.26;24422 B07680.103;26358 B07680.28;27220 B07680.29;26358 B07680.30;27220 B07680.99;30690 B07680.32;31220 B07680.33;25243 B07680.34;25503 B07680.35;28809 B07680.36;29529 B07680.37;28809 B07680.38;29529 B07680.39;31572 B07680.40;31964 B07680.41;32400 B07680.42;32934 B07680.43;33632 B07680.44;34157 B07680.45;33632 B07680.46;34157 B07680.47;34451 B07680.48;34584 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1005609) 33554432, degreeTerms% "06754 1;06758 -1;17248 -1;17408 -1;19636 -2;19829 -2;23349 -1;23437 -1;24343 -1;24422 -1;27085 -2;27220 -2;31168 -1;31220 -1;25441 -1;25503 -1;29373 -2;29529 -2;31910 -1;31964 -1;32876 -1;32934 -1;34066 -2;34157 -2;34512 -1;34584 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06758 B07680.17;17248 B07680.117;17408 B07680.19;19636 B07680.51;19829 B07680.21;19636 B07680.52;19829 B07680.23;23349 B07680.53;23437 B07680.25;24343 B07680.54;24422 B07680.103;27085 B07680.55;27220 B07680.29;27085 B07680.56;27220 B07680.99;31168 B07680.57;31220 B07680.33;25441 B07680.58;25503 B07680.35;29373 B07680.59;29529 B07680.37;29373 B07680.60;29529 B07680.39;31910 B07680.61;31964 B07680.41;32876 B07680.62;32934 B07680.43;34066 B07680.63;34157 B07680.45;34066 B07680.64;34157 B07680.47;34512 B07680.65;34584 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2311269) 67108864, degreeTerms% "06754 1;06757 -1;18496 -1;18775 -1;19636 -1;19829 -1;22827 -1;23102 -1;23349 -1;23437 -1;26137 -1;26358 -1;27085 -1;27220 -1;30646 -1;30690 -1;31168 -1;31220 -1;28677 -1;28809 -1;29373 -1;29529 -1;31526 -1;31572 -1;31910 -1;31964 -1;33554 -1;33632 -1;34066 -1;34157 -1;34413 -1;34451 -1;34512 -1;34584 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06757 B07680.100;18496 B07680.66;18775 B07680.20;19636 B07680.51;19829 B07680.21;22827 B07680.67;23102 B07680.24;23349 B07680.53;23437 B07680.25;26137 B07680.68;26358 B07680.28;27085 B07680.55;27220 B07680.29;30646 B07680.69;30690 B07680.32;31168 B07680.57;31220 B07680.33;28677 B07680.70;28809 B07680.36;29373 B07680.59;29529 B07680.37;31526 B07680.71;31572 B07680.40;31910 B07680.61;31964 B07680.41;33554 B07680.72;33632 B07680.44;34066 B07680.63;34157 B07680.45;34413 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2311269) 67108864, degreeTerms% "06754 1;06757 -1;18496 -1;18775 -1;19636 -1;19829 -1;22827 -1;23102 -1;23349 -1;23437 -1;26137 -1;26358 -1;27085 -1;27220 -1;30646 -1;30690 -1;31168 -1;31220 -1;28677 -1;28809 -1;29373 -1;29529 -1;31526 -1;31572 -1;31910 -1;31964 -1;33554 -1;33632 -1;34066 -1;34157 -1;34413 -1;34451 -1;34512 -1;34584 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06757 B07680.100;18496 B07680.66;18775 B07680.20;19636 B07680.51;19829 B07680.21;22827 B07680.67;23102 B07680.24;23349 B07680.53;23437 B07680.25;26137 B07680.68;26358 B07680.28;27085 B07680.55;27220 B07680.29;30646 B07680.69;30690 B07680.32;31168 B07680.57;31220 B07680.33;28677 B07680.70;28809 B07680.36;29373 B07680.59;29529 B07680.37;31526 B07680.71;31572 B07680.40;31910 B07680.61;31964 B07680.41;33554 B07680.72;33632 B07680.44;34066 B07680.63;34157 B07680.45;34413 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-53587) 33554432, degreeTerms% "06754 1;06756 -1;21943 -1;22381 -1;24343 -1;24422 -1;26137 -2;26358 -2;27085 -2;27220 -2;30646 -1;30690 -1;31168 -1;31220 -1;32352 -1;32400 -1;32876 -1;32934 -1;33554 -2;33632 -2;34066 -2;34157 -2;34413 -1;34451 -1;34512 -1;34584 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06756 B07680.17;21943 B07680.78;22381 B07680.26;24343 B07680.54;24422 B07680.103;26137 B07680.68;26358 B07680.28;27085 B07680.55;27220 B07680.29;26137 B07680.75;26358 B07680.30;27085 B07680.56;27220 B07680.99;30646 B07680.69;30690 B07680.32;31168 B07680.57;31220 B07680.33;32352 B07680.79;32400 B07680.42;32876 B07680.62;32934 B07680.43;33554 B07680.72;33632 B07680.44;34066 B07680.63;34157 B07680.45;33554 B07680.77;33632 B07680.46;34066 B07680.64;34157 B07680.47;34413 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2397727) 67108864, degreeTerms% "06754 1;06755 -1;25059 -1;25243 -1;25441 -1;25503 -1;28677 -2;28809 -2;29373 -2;29529 -2;31526 -1;31572 -1;31910 -1;31964 -1;32352 -1;32400 -1;32876 -1;32934 -1;33554 -2;33632 -2;34066 -2;34157 -2;34413 -1;34451 -1;34512 -1;34584 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06755 B07680.17;25059 B07680.80;25243 B07680.34;25441 B07680.58;25503 B07680.35;28677 B07680.70;28809 B07680.36;29373 B07680.59;29529 B07680.37;28677 B07680.76;28809 B07680.38;29373 B07680.60;29529 B07680.39;31526 B07680.71;31572 B07680.40;31910 B07680.61;31964 B07680.41;32352 B07680.79;32400 B07680.42;32876 B07680.62;32934 B07680.43;33554 B07680.72;33632 B07680.44;34066 B07680.63;34157 B07680.45;33554 B07680.77;33632 B07680.46;34066 B07680.64;34157 B07680.47;34413 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-609093) 67108864, degreeTerms% "06760 1;06765 -1;16633 -1;17409 -1;18772 -2;19830 -2;23103 -1;23438 -1;22384 -1;24423 -1;26357 -2;27222 -2;30691 -1;31221 -1;25245 -1;25505 -1;28812 -2;29532 -2;31573 -1;31965 -1;32401 -1;32935 -1;33633 -2;34158 -2;34452 -1;34585 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06765 B07680.17;16633 B07680.18;17409 B07680.19;18772 B07680.20;19830 B07680.21;18772 B07680.22;19830 B07680.23;23103 B07680.24;23438 B07680.25;22384 B07680.26;24423 B07680.27;26357 B07680.28;27222 B07680.29;26357 B07680.30;27222 B07680.99;30691 B07680.32;31221 B07680.33;25245 B07680.34;25505 B07680.35;28812 B07680.36;29532 B07680.37;28812 B07680.38;29532 B07680.39;31573 B07680.40;31965 B07680.41;32401 B07680.42;32935 B07680.43;33633 B07680.44;34158 B07680.45;33633 B07680.46;34158 B07680.47;34452 B07680.48;34585 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (14691) 4194304, degreeTerms% "06760 1;06764 -1;17252 -1;17409 -1;19637 -2;19830 -2;23350 -1;23438 -1;24347 -1;24423 -1;27088 -2;27222 -2;31169 -1;31221 -1;25443 -1;25505 -1;29376 -2;29532 -2;31913 -1;31965 -1;32877 -1;32935 -1;34067 -2;34158 -2;34513 -1;34585 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06764 B07680.17;17252 B07680.50;17409 B07680.19;19637 B07680.51;19830 B07680.21;19637 B07680.52;19830 B07680.23;23350 B07680.53;23438 B07680.25;24347 B07680.54;24423 B07680.27;27088 B07680.55;27222 B07680.29;27088 B07680.56;27222 B07680.99;31169 B07680.57;31221 B07680.33;25443 B07680.58;25505 B07680.35;29376 B07680.59;29532 B07680.37;29376 B07680.60;29532 B07680.39;31913 B07680.61;31965 B07680.41;32877 B07680.62;32935 B07680.43;34067 B07680.63;34158 B07680.45;34067 B07680.64;34158 B07680.47;34513 B07680.65;34585 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (109045) 67108864, degreeTerms% "06760 1;06763 -1;18493 -1;18772 -1;19637 -1;19830 -1;22828 -1;23103 -1;23350 -1;23438 -1;26136 -1;26357 -1;27088 -1;27222 -1;30647 -1;30691 -1;31169 -1;31221 -1;28680 -1;28812 -1;29376 -1;29532 -1;31529 -1;31573 -1;31913 -1;31965 -1;33555 -1;33633 -1;34067 -1;34158 -1;34414 -1;34452 -1;34513 -1;34585 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06763 B07680.100;18493 B07680.66;18772 B07680.20;19637 B07680.51;19830 B07680.21;22828 B07680.67;23103 B07680.24;23350 B07680.53;23438 B07680.25;26136 B07680.68;26357 B07680.28;27088 B07680.55;27222 B07680.29;30647 B07680.69;30691 B07680.32;31169 B07680.57;31221 B07680.33;28680 B07680.70;28812 B07680.36;29376 B07680.59;29532 B07680.37;31529 B07680.71;31573 B07680.40;31913 B07680.61;31965 B07680.41;33555 B07680.72;33633 B07680.44;34067 B07680.63;34158 B07680.45;34414 B07680.73;34452 B07680.48;34513 B07680.65;34585 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (109045) 67108864, degreeTerms% "06760 1;06763 -1;18493 -1;18772 -1;19637 -1;19830 -1;22828 -1;23103 -1;23350 -1;23438 -1;26136 -1;26357 -1;27088 -1;27222 -1;30647 -1;30691 -1;31169 -1;31221 -1;28680 -1;28812 -1;29376 -1;29532 -1;31529 -1;31573 -1;31913 -1;31965 -1;33555 -1;33633 -1;34067 -1;34158 -1;34414 -1;34452 -1;34513 -1;34585 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1863109) 67108864, degreeTerms% "06760 1;06762 -1;21946 -1;22384 -1;24347 -1;24423 -1;26136 -2;26357 -2;27088 -2;27222 -2;30647 -1;30691 -1;31169 -1;31221 -1;32353 -1;32401 -1;32877 -1;32935 -1;33555 -2;33633 -2;34067 -2;34158 -2;34414 -1;34452 -1;34513 -1;34585 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06762 B07680.17;21946 B07680.78;22384 B07680.26;24347 B07680.54;24423 B07680.27;26136 B07680.68;26357 B07680.28;27088 B07680.55;27222 B07680.29;26136 B07680.75;26357 B07680.30;27088 B07680.56;27222 B07680.99;30647 B07680.69;30691 B07680.32;31169 B07680.57;31221 B07680.33;32353 B07680.79;32401 B07680.42;32877 B07680.62;32935 B07680.43;33555 B07680.72;33633 B07680.44;34067 B07680.63;34158 B07680.45;33555 B07680.77;33633 B07680.46;34067 B07680.64;34158 B07680.47;34414 B07680.73;34452 B07680.48;34513 B07680.65;34585 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-62655) 33554432, degreeTerms% "06760 1;06761 -1;25061 -1;25245 -1;25443 -1;25505 -1;28680 -2;28812 -2;29376 -2;29532 -2;31529 -1;31573 -1;31913 -1;31965 -1;32353 -1;32401 -1;32877 -1;32935 -1;33555 -2;33633 -2;34067 -2;34158 -2;34414 -1;34452 -1;34513 -1;34585 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06761 B07680.17;25061 B07680.80;25245 B07680.34;25443 B07680.58;25505 B07680.35;28680 B07680.70;28812 B07680.36;29376 B07680.59;29532 B07680.37;28680 B07680.76;28812 B07680.38;29376 B07680.60;29532 B07680.39;31529 B07680.71;31573 B07680.40;31913 B07680.61;31965 B07680.41;32353 B07680.79;32401 B07680.42;32877 B07680.62;32935 B07680.43;33555 B07680.72;33633 B07680.44;34067 B07680.63;34158 B07680.45;33555 B07680.77;33633 B07680.46;34067 B07680.64;34158 B07680.47;34414 B07680.73;34452 B07680.48;34513 B07680.65;34585 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-374397) 33554432, degreeTerms% "03099 1;03103 -1;06772 -1;08071 -1;10627 -1;11485 -1;10711 -1;11530 -1;13971 -1;14331 -1;13010 -1;14495 -1;14725 -1;15131 -1;14875 -1;15202 -1;15487 -1;15636 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03103 B07680.0;06772 B07680.91;08071 B07680.81;10627 B07680.92;11485 B07680.83;10711 B07680.93;11530 B07680.85;13971 B07680.94;14331 B07680.87;13010 B07680.3;14495 B07680.4;14725 B07680.7;15131 B07680.8;14875 B07680.11;15202 B07680.12;15487 B07680.121;15636 B07680.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2673) 8388608, degreeTerms% "03099 1;03108 -1;06660 -1;08071 -1;10415 -1;11485 -1;10478 -1;11530 -1;13831 -1;14331 -1;12878 -1;14495 -1;14686 -1;15131 -1;14830 -1;15202 -1;15455 -1;15636 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03108 B07680.0;06660 B07680.17;08071 B07680.81;10415 B07680.82;11485 B07680.83;10478 B07680.84;11530 B07680.85;13831 B07680.86;14331 B07680.87;12878 B07680.2;14495 B07680.4;14686 B07680.6;15131 B07680.8;14830 B07680.10;15202 B07680.12;15455 B07680.14;15636 B07680.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-137965) 8388608, degreeTerms% "03099 1;03102 -1;08341 -1;10627 -1;10415 -1;11485 -1;10997 -1;13971 -1;13831 -1;14331 -1;11117 -1;14725 -1;14686 -1;15131 -1;11788 -1;15487 -1;15455 -1;15636 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03102 B07680.0;08341 B07680.97;10415 B07680.82;10627 B07680.92;11485 B07680.83;10997 B07680.98;13831 B07680.86;13971 B07680.94;14331 B07680.87;11117 B07680.5;14686 B07680.6;14725 B07680.7;15131 B07680.8;11788 B07680.122;15455 B07680.14;15487 B07680.121;15636 B07680.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-158009) 67108864, degreeTerms% "03099 1;03101 -1;08442 -1;10711 -1;10478 -1;11530 -1;10997 -1;13971 -1;13831 -1;14331 -1;11245 -1;14875 -1;14830 -1;15202 -1;11788 -1;15487 -1;15455 -1;15636 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03101 B07680.0;08442 B07680.102;10478 B07680.84;10711 B07680.93;11530 B07680.85;10997 B07680.98;13831 B07680.86;13971 B07680.94;14331 B07680.87;11245 B07680.9;14830 B07680.10;14875 B07680.11;15202 B07680.12;11788 B07680.122;15455 B07680.14;15487 B07680.121;15636 B07680.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1564101) 67108864, degreeTerms% "03099 1;03100 -1;09156 -1;13010 -1;12878 -1;14495 -1;11117 -1;14725 -1;14686 -1;15131 -1;11245 -1;14875 -1;14830 -1;15202 -1;11788 -1;15487 -1;15455 -1;15636 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03100 B07680.0;09156 B07680.1;12878 B07680.2;13010 B07680.3;14495 B07680.4;11117 B07680.5;14686 B07680.6;14725 B07680.7;15131 B07680.8;11245 B07680.9;14830 B07680.10;14875 B07680.11;15202 B07680.12;11788 B07680.122;15455 B07680.14;15487 B07680.121;15636 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1799487) 67108864, degreeTerms% "06766 1;06772 -1;16634 -1;17410 -1;18776 -1;19831 -1;18788 -1;19835 -1;23105 -1;23439 -1;22392 -1;24424 -1;26361 -1;27223 -1;26379 -1;27230 -1;30703 -1;31239 -1;25259 -1;25517 -1;28820 -1;29548 -1;28826 -1;29554 -1;31585 -1;31983 -1;32411 -1;32951 -1;33652 -1;34185 -1;33656 -1;34189 -1;34453 -1;34586 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06772 B07680.17;16634 B07680.18;17410 B07680.19;18776 B07680.20;19831 B07680.21;18788 B07680.22;19835 B07680.23;23105 B07680.24;23439 B07680.25;22392 B07680.26;24424 B07680.27;26361 B07680.28;27223 B07680.29;26379 B07680.30;27230 B07680.31;30703 B07680.32;31239 B07680.33;25259 B07680.34;25517 B07680.35;28820 B07680.36;29548 B07680.37;28826 B07680.38;29554 B07680.39;31585 B07680.40;31983 B07680.41;32411 B07680.42;32951 B07680.43;33652 B07680.44;34185 B07680.45;33656 B07680.46;34189 B07680.47;34453 B07680.48;34586 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1225939) 33554432, degreeTerms% "06766 1;06771 -1;17236 -1;17410 -1;19639 -1;19831 -1;19645 -1;19835 -1;23352 -1;23439 -1;24353 -1;24424 -1;27090 -1;27223 -1;27108 -1;27230 -1;31174 -1;31239 -1;25428 -1;25517 -1;29392 -1;29548 -1;29398 -1;29554 -1;31918 -1;31983 -1;32893 -1;32951 -1;34094 -1;34185 -1;34098 -1;34189 -1;34514 -1;34586 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06771 B07680.17;17236 B07680.117;17410 B07680.19;19639 B07680.51;19831 B07680.21;19645 B07680.52;19835 B07680.23;23352 B07680.53;23439 B07680.25;24353 B07680.54;24424 B07680.27;27090 B07680.55;27223 B07680.29;27108 B07680.56;27230 B07680.31;31174 B07680.57;31239 B07680.33;25428 B07680.118;25517 B07680.35;29392 B07680.59;29548 B07680.37;29398 B07680.60;29554 B07680.39;31918 B07680.61;31983 B07680.41;32893 B07680.62;32951 B07680.43;34094 B07680.63;34185 B07680.45;34098 B07680.64;34189 B07680.47;34514 B07680.65;34586 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1049671) 67108864, degreeTerms% "06766 1;06770 -1;18497 -1;18776 -1;19639 -1;19831 -1;22830 -1;23105 -1;23352 -1;23439 -1;26140 -1;26361 -1;27090 -1;27223 -1;30648 -1;30703 -1;31174 -1;31239 -1;28688 -1;28820 -1;29392 -1;29548 -1;31530 -1;31585 -1;31918 -1;31983 -1;33574 -1;33652 -1;34094 -1;34185 -1;34415 -1;34453 -1;34514 -1;34586 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06770 B07680.17;18497 B07680.66;18776 B07680.20;19639 B07680.51;19831 B07680.21;22830 B07680.67;23105 B07680.24;23352 B07680.53;23439 B07680.25;26140 B07680.68;26361 B07680.28;27090 B07680.55;27223 B07680.29;30648 B07680.69;30703 B07680.32;31174 B07680.57;31239 B07680.33;28688 B07680.70;28820 B07680.36;29392 B07680.59;29548 B07680.37;31530 B07680.71;31585 B07680.40;31918 B07680.61;31983 B07680.41;33574 B07680.72;33652 B07680.44;34094 B07680.63;34185 B07680.45;34415 B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1098543) 67108864, degreeTerms% "06766 1;06769 -1;18509 -1;18788 -1;19645 -1;19835 -1;22830 -1;23105 -1;23352 -1;23439 -1;26158 -1;26379 -1;27108 -1;27230 -1;30648 -1;30703 -1;31174 -1;31239 -1;28694 -1;28826 -1;29398 -1;29554 -1;31530 -1;31585 -1;31918 -1;31983 -1;33578 -1;33656 -1;34098 -1;34189 -1;34415 -1;34453 -1;34514 -1;34586 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06769 B07680.17;18509 B07680.74;18788 B07680.22;19645 B07680.52;19835 B07680.23;22830 B07680.67;23105 B07680.24;23352 B07680.53;23439 B07680.25;26158 B07680.75;26379 B07680.30;27108 B07680.56;27230 B07680.31;30648 B07680.69;30703 B07680.32;31174 B07680.57;31239 B07680.33;28694 B07680.76;28826 B07680.38;29398 B07680.60;29554 B07680.39;31530 B07680.71;31585 B07680.40;31918 B07680.61;31983 B07680.41;33578 B07680.77;33656 B07680.46;34098 B07680.64;34189 B07680.47;34415 B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (34691) 8388608, degreeTerms% "06766 1;06768 -1;21954 -1;22392 -1;24353 -1;24424 -1;26140 -1;26361 -1;27090 -1;27223 -1;26158 -1;26379 -1;27108 -1;27230 -1;30648 -1;30703 -1;31174 -1;31239 -1;32363 -1;32411 -1;32893 -1;32951 -1;33574 -1;33652 -1;34094 -1;34185 -1;33578 -1;33656 -1;34098 -1;34189 -1;34415 -1;34453 -1;34514 -1;34586 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06768 B07680.17;21954 B07680.78;22392 B07680.26;24353 B07680.54;24424 B07680.27;26140 B07680.68;26361 B07680.28;27090 B07680.55;27223 B07680.29;26158 B07680.75;26379 B07680.30;27108 B07680.56;27230 B07680.31;30648 B07680.69;30703 B07680.32;31174 B07680.57;31239 B07680.33;32363 B07680.79;32411 B07680.42;32893 B07680.62;32951 B07680.43;33574 B07680.72;33652 B07680.44;34094 B07680.63;34185 B07680.45;33578 B07680.77;33656 B07680.46;34098 B07680.64;34189 B07680.47;34415 B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2591) 33554432, degreeTerms% "06766 1;06767 -1;25075 -1;25259 -1;25428 -1;25517 -1;28688 -1;28820 -1;29392 -1;29548 -1;28694 -1;28826 -1;29398 -1;29554 -1;31530 -1;31585 -1;31918 -1;31983 -1;32363 -1;32411 -1;32893 -1;32951 -1;33574 -1;33652 -1;34094 -1;34185 -1;33578 -1;33656 -1;34098 -1;34189 -1;34415 -1;34453 -1;34514 -1;34586 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06767 B07680.17;25075 B07680.80;25259 B07680.34;25428 B07680.118;25517 B07680.35;28688 B07680.70;28820 B07680.36;29392 B07680.59;29548 B07680.37;28694 B07680.76;28826 B07680.38;29398 B07680.60;29554 B07680.39;31530 B07680.71;31585 B07680.40;31918 B07680.61;31983 B07680.41;32363 B07680.79;32411 B07680.42;32893 B07680.62;32951 B07680.43;33574 B07680.72;33652 B07680.44;34094 B07680.63;34185 B07680.45;33578 B07680.77;33656 B07680.46;34098 B07680.64;34189 B07680.47;34415 B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1515149) 67108864, degreeTerms% "03117 1;03120 -1;06778 -1;08076 -1;10648 -2;11492 -2;13977 -1;14337 -1;13016 -1;14505 -1;14778 -2;15150 -2;15493 -1;15642 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03120 B07680.0;06778 B07680.91;08076 B07680.81;10648 B07680.92;11492 B07680.83;10648 B07680.93;11492 B07680.85;13977 B07680.94;14337 B07680.87;13016 B07680.3;14505 B07680.4;14778 B07680.7;15150 B07680.8;14778 B07680.95;15150 B07680.89;15493 B07680.121;15642 B07680.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2200375) 67108864, degreeTerms% "03117 1;03124 -1;06666 -1;08076 -1;10422 -2;11492 -2;13837 -1;14337 -1;12884 -1;14505 -1;14706 -2;15150 -2;15461 -1;15642 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03124 B07680.0;06666 B07680.17;08076 B07680.81;10422 B07680.82;11492 B07680.83;10422 B07680.84;11492 B07680.85;13837 B07680.86;14337 B07680.87;12884 B07680.2;14505 B07680.4;14706 B07680.88;15150 B07680.8;14706 B07680.10;15150 B07680.89;15461 B07680.90;15642 B07680.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1020897) 67108864, degreeTerms% "03117 1;03119 -1;08368 -1;10648 -1;10422 -1;11492 -1;11017 -1;13977 -1;13837 -1;14337 -1;11158 -1;14778 -1;14706 -1;15150 -1;11800 -1;15493 -1;15461 -1;15642 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03119 B07680.96;08368 B07680.97;10422 B07680.82;10648 B07680.92;11492 B07680.83;11017 B07680.98;13837 B07680.86;13977 B07680.94;14337 B07680.87;11158 B07680.5;14706 B07680.88;14778 B07680.7;15150 B07680.8;11800 B07680.122;15461 B07680.90;15493 B07680.121;15642 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1020897) 67108864, degreeTerms% "03117 1;03119 -1;08368 -1;10648 -1;10422 -1;11492 -1;11017 -1;13977 -1;13837 -1;14337 -1;11158 -1;14778 -1;14706 -1;15150 -1;11800 -1;15493 -1;15461 -1;15642 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-74707) 4194304, degreeTerms% "03117 1;03118 -1;09169 -1;13016 -1;12884 -1;14505 -1;11158 -2;14778 -2;14706 -2;15150 -2;11800 -1;15493 -1;15461 -1;15642 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03118 B07680.0;09169 B07680.1;12884 B07680.2;13016 B07680.3;14505 B07680.4;11158 B07680.5;14706 B07680.88;14778 B07680.7;15150 B07680.8;11158 B07680.9;14706 B07680.10;14778 B07680.95;15150 B07680.89;11800 B07680.122;15461 B07680.90;15493 B07680.121;15642 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4704285) 67108864, degreeTerms% "06773 1;06778 -1;16635 -1;17411 -1;18779 -2;19832 -2;23106 -1;23440 -1;22393 -1;24426 -1;26365 -2;27226 -2;30704 -1;31240 -1;25260 -1;25518 -1;28821 -2;29549 -2;31586 -1;31984 -1;32412 -1;32952 -1;33653 -2;34186 -2;34454 -1;34587 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06778 B07680.17;16635 B07680.18;17411 B07680.19;18779 B07680.20;19832 B07680.21;18779 B07680.22;19832 B07680.23;23106 B07680.24;23440 B07680.25;22393 B07680.26;24426 B07680.27;26365 B07680.28;27226 B07680.29;26365 B07680.30;27226 B07680.99;30704 B07680.32;31240 B07680.33;25260 B07680.34;25518 B07680.35;28821 B07680.36;29549 B07680.37;28821 B07680.38;29549 B07680.39;31586 B07680.40;31984 B07680.41;32412 B07680.42;32952 B07680.43;33653 B07680.44;34186 B07680.45;33653 B07680.46;34186 B07680.47;34454 B07680.48;34587 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4433741) 67108864, degreeTerms% "06773 1;06777 -1;17237 -1;17411 -1;19640 -2;19832 -2;23353 -1;23440 -1;24354 -1;24426 -1;27093 -2;27226 -2;31175 -1;31240 -1;25429 -1;25518 -1;29393 -2;29549 -2;31919 -1;31984 -1;32894 -1;32952 -1;34095 -2;34186 -2;34515 -1;34587 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06777 B07680.17;17237 B07680.117;17411 B07680.19;19640 B07680.51;19832 B07680.21;19640 B07680.52;19832 B07680.23;23353 B07680.53;23440 B07680.25;24354 B07680.54;24426 B07680.27;27093 B07680.55;27226 B07680.29;27093 B07680.56;27226 B07680.99;31175 B07680.57;31240 B07680.33;25429 B07680.118;25518 B07680.35;29393 B07680.59;29549 B07680.37;29393 B07680.60;29549 B07680.39;31919 B07680.61;31984 B07680.41;32894 B07680.62;32952 B07680.43;34095 B07680.63;34186 B07680.45;34095 B07680.64;34186 B07680.47;34515 B07680.65;34587 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (897643) 33554432, degreeTerms% "06773 1;06776 -1;18500 -1;18779 -1;19640 -1;19832 -1;22831 -1;23106 -1;23353 -1;23440 -1;26144 -1;26365 -1;27093 -1;27226 -1;30649 -1;30704 -1;31175 -1;31240 -1;28689 -1;28821 -1;29393 -1;29549 -1;31531 -1;31586 -1;31919 -1;31984 -1;33575 -1;33653 -1;34095 -1;34186 -1;34416 -1;34454 -1;34515 -1;34587 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06776 B07680.100;18500 B07680.66;18779 B07680.20;19640 B07680.51;19832 B07680.21;22831 B07680.67;23106 B07680.24;23353 B07680.53;23440 B07680.25;26144 B07680.68;26365 B07680.28;27093 B07680.55;27226 B07680.29;30649 B07680.69;30704 B07680.32;31175 B07680.57;31240 B07680.33;28689 B07680.70;28821 B07680.36;29393 B07680.59;29549 B07680.37;31531 B07680.71;31586 B07680.40;31919 B07680.61;31984 B07680.41;33575 B07680.72;33653 B07680.44;34095 B07680.63;34186 B07680.45;34416 B07680.73;34454 B07680.48;34515 B07680.65;34587 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (897643) 33554432, degreeTerms% "06773 1;06776 -1;18500 -1;18779 -1;19640 -1;19832 -1;22831 -1;23106 -1;23353 -1;23440 -1;26144 -1;26365 -1;27093 -1;27226 -1;30649 -1;30704 -1;31175 -1;31240 -1;28689 -1;28821 -1;29393 -1;29549 -1;31531 -1;31586 -1;31919 -1;31984 -1;33575 -1;33653 -1;34095 -1;34186 -1;34416 -1;34454 -1;34515 -1;34587 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7501095) 33554432, degreeTerms% "06773 1;06775 -1;21955 -1;22393 -1;24354 -1;24426 -1;26144 -2;26365 -2;27093 -2;27226 -2;30649 -1;30704 -1;31175 -1;31240 -1;32364 -1;32412 -1;32894 -1;32952 -1;33575 -2;33653 -2;34095 -2;34186 -2;34416 -1;34454 -1;34515 -1;34587 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06775 B07680.17;21955 B07680.78;22393 B07680.26;24354 B07680.54;24426 B07680.27;26144 B07680.68;26365 B07680.28;27093 B07680.55;27226 B07680.29;26144 B07680.75;26365 B07680.30;27093 B07680.56;27226 B07680.99;30649 B07680.69;30704 B07680.32;31175 B07680.57;31240 B07680.33;32364 B07680.79;32412 B07680.42;32894 B07680.62;32952 B07680.43;33575 B07680.72;33653 B07680.44;34095 B07680.63;34186 B07680.45;33575 B07680.77;33653 B07680.46;34095 B07680.64;34186 B07680.47;34416 B07680.73;34454 B07680.48;34515 B07680.65;34587 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-965969) 67108864, degreeTerms% "06773 1;06774 -1;25076 -1;25260 -1;25429 -1;25518 -1;28689 -2;28821 -2;29393 -2;29549 -2;31531 -1;31586 -1;31919 -1;31984 -1;32364 -1;32412 -1;32894 -1;32952 -1;33575 -2;33653 -2;34095 -2;34186 -2;34416 -1;34454 -1;34515 -1;34587 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06774 B07680.17;25076 B07680.80;25260 B07680.34;25429 B07680.118;25518 B07680.35;28689 B07680.70;28821 B07680.36;29393 B07680.59;29549 B07680.37;28689 B07680.76;28821 B07680.38;29393 B07680.60;29549 B07680.39;31531 B07680.71;31586 B07680.40;31919 B07680.61;31984 B07680.41;32364 B07680.79;32412 B07680.42;32894 B07680.62;32952 B07680.43;33575 B07680.72;33653 B07680.44;34095 B07680.63;34186 B07680.45;33575 B07680.77;33653 B07680.46;34095 B07680.64;34186 B07680.47;34416 B07680.73;34454 B07680.48;34515 B07680.65;34587 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-964911) 67108864, degreeTerms% "03136 1;03140 -1;06785 -1;08083 -1;10655 -1;11498 -1;10718 -1;11543 -1;13984 -1;14343 -1;12978 -1;14500 -1;14764 -1;15143 -1;14868 -1;15207 -1;15502 -1;15649 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03140 B07680.0;06785 B07680.91;08083 B07680.81;10655 B07680.92;11498 B07680.83;10718 B07680.93;11543 B07680.85;13984 B07680.94;14343 B07680.87;12978 B07680.3;14500 B07680.101;14764 B07680.7;15143 B07680.8;14868 B07680.11;15207 B07680.89;15502 B07680.121;15649 B07680.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3031835) 67108864, degreeTerms% "03136 1;03145 -1;06673 -1;08083 -1;10429 -1;11498 -1;10485 -1;11543 -1;13851 -1;14343 -1;12840 -1;14500 -1;14692 -1;15143 -1;14738 -1;15207 -1;15468 -1;15649 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03145 B07680.0;06673 B07680.17;08083 B07680.81;10429 B07680.82;11498 B07680.83;10485 B07680.84;11543 B07680.85;13851 B07680.86;14343 B07680.87;12840 B07680.2;14500 B07680.101;14692 B07680.88;15143 B07680.8;14738 B07680.10;15207 B07680.89;15468 B07680.90;15649 B07680.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2076011) 67108864, degreeTerms% "03136 1;03139 -1;08375 -1;10655 -1;10429 -1;11498 -1;11035 -1;13984 -1;13851 -1;14343 -1;11137 -1;14764 -1;14692 -1;15143 -1;11810 -1;15502 -1;15468 -1;15649 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03139 B07680.0;08375 B07680.97;10429 B07680.82;10655 B07680.92;11498 B07680.83;11035 B07680.98;13851 B07680.86;13984 B07680.94;14343 B07680.87;11137 B07680.5;14692 B07680.88;14764 B07680.7;15143 B07680.8;11810 B07680.122;15468 B07680.90;15502 B07680.121;15649 B07680.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-262061) 8388608, degreeTerms% "03136 1;03138 -1;08449 -1;10718 -1;10485 -1;11543 -1;11035 -1;13984 -1;13851 -1;14343 -1;11218 -1;14868 -1;14738 -1;15207 -1;11810 -1;15502 -1;15468 -1;15649 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03138 B07680.0;08449 B07680.102;10485 B07680.84;10718 B07680.93;11543 B07680.85;11035 B07680.98;13851 B07680.86;13984 B07680.94;14343 B07680.87;11218 B07680.9;14738 B07680.10;14868 B07680.11;15207 B07680.89;11810 B07680.122;15468 B07680.90;15502 B07680.121;15649 B07680.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1110761) 33554432, degreeTerms% "03136 1;03137 -1;09113 -1;12978 -1;12840 -1;14500 -1;11137 -1;14764 -1;14692 -1;15143 -1;11218 -1;14868 -1;14738 -1;15207 -1;11810 -1;15502 -1;15468 -1;15649 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03137 B07680.0;09113 B07680.1;12840 B07680.2;12978 B07680.3;14500 B07680.101;11137 B07680.5;14692 B07680.88;14764 B07680.7;15143 B07680.8;11218 B07680.9;14738 B07680.10;14868 B07680.11;15207 B07680.89;11810 B07680.122;15468 B07680.90;15502 B07680.121;15649 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2763927) 33554432, degreeTerms% "06779 1;06785 -1;16636 -1;17412 -1;18780 -1;19833 -1;18789 -1;19837 -1;23107 -1;23441 -1;22387 -1;24425 -1;26364 -1;27225 -1;26377 -1;27231 -1;30705 -1;31241 -1;25261 -1;25519 -1;28822 -1;29550 -1;28827 -1;29555 -1;31587 -1;31985 -1;32413 -1;32953 -1;33654 -1;34187 -1;33657 -1;34190 -1;34455 -1;34588 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06785 B07680.17;16636 B07680.18;17412 B07680.19;18780 B07680.20;19833 B07680.21;18789 B07680.22;19837 B07680.23;23107 B07680.24;23441 B07680.25;22387 B07680.26;24425 B07680.103;26364 B07680.28;27225 B07680.29;26377 B07680.30;27231 B07680.99;30705 B07680.32;31241 B07680.33;25261 B07680.34;25519 B07680.35;28822 B07680.36;29550 B07680.37;28827 B07680.38;29555 B07680.39;31587 B07680.40;31985 B07680.41;32413 B07680.42;32953 B07680.43;33654 B07680.44;34187 B07680.45;33657 B07680.46;34190 B07680.47;34455 B07680.48;34588 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4588007) 67108864, degreeTerms% "06779 1;06784 -1;17238 -1;17412 -1;19642 -1;19833 -1;19647 -1;19837 -1;23355 -1;23441 -1;24349 -1;24425 -1;27092 -1;27225 -1;27104 -1;27231 -1;31176 -1;31241 -1;25431 -1;25519 -1;29394 -1;29550 -1;29399 -1;29555 -1;31920 -1;31985 -1;32895 -1;32953 -1;34096 -1;34187 -1;34099 -1;34190 -1;34516 -1;34588 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06784 B07680.17;17238 B07680.117;17412 B07680.19;19642 B07680.51;19833 B07680.21;19647 B07680.52;19837 B07680.23;23355 B07680.53;23441 B07680.25;24349 B07680.54;24425 B07680.103;27092 B07680.55;27225 B07680.29;27104 B07680.56;27231 B07680.99;31176 B07680.57;31241 B07680.33;25431 B07680.118;25519 B07680.35;29394 B07680.59;29550 B07680.37;29399 B07680.60;29555 B07680.39;31920 B07680.61;31985 B07680.41;32895 B07680.62;32953 B07680.43;34096 B07680.63;34187 B07680.45;34099 B07680.64;34190 B07680.47;34516 B07680.65;34588 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-18271) 524288, degreeTerms% "06779 1;06783 -1;18501 -1;18780 -1;19642 -1;19833 -1;22832 -1;23107 -1;23355 -1;23441 -1;26143 -1;26364 -1;27092 -1;27225 -1;30650 -1;30705 -1;31176 -1;31241 -1;28690 -1;28822 -1;29394 -1;29550 -1;31532 -1;31587 -1;31920 -1;31985 -1;33576 -1;33654 -1;34096 -1;34187 -1;34417 -1;34455 -1;34516 -1;34588 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06783 B07680.17;18501 B07680.66;18780 B07680.20;19642 B07680.51;19833 B07680.21;22832 B07680.67;23107 B07680.24;23355 B07680.53;23441 B07680.25;26143 B07680.68;26364 B07680.28;27092 B07680.55;27225 B07680.29;30650 B07680.69;30705 B07680.32;31176 B07680.57;31241 B07680.33;28690 B07680.70;28822 B07680.36;29394 B07680.59;29550 B07680.37;31532 B07680.71;31587 B07680.40;31920 B07680.61;31985 B07680.41;33576 B07680.72;33654 B07680.44;34096 B07680.63;34187 B07680.45;34417 B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5752049) 67108864, degreeTerms% "06779 1;06782 -1;18510 -1;18789 -1;19647 -1;19837 -1;22832 -1;23107 -1;23355 -1;23441 -1;26156 -1;26377 -1;27104 -1;27231 -1;30650 -1;30705 -1;31176 -1;31241 -1;28695 -1;28827 -1;29399 -1;29555 -1;31532 -1;31587 -1;31920 -1;31985 -1;33579 -1;33657 -1;34099 -1;34190 -1;34417 -1;34455 -1;34516 -1;34588 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06782 B07680.17;18510 B07680.74;18789 B07680.22;19647 B07680.52;19837 B07680.23;22832 B07680.67;23107 B07680.24;23355 B07680.53;23441 B07680.25;26156 B07680.75;26377 B07680.30;27104 B07680.56;27231 B07680.99;30650 B07680.69;30705 B07680.32;31176 B07680.57;31241 B07680.33;28695 B07680.76;28827 B07680.38;29399 B07680.60;29555 B07680.39;31532 B07680.71;31587 B07680.40;31920 B07680.61;31985 B07680.41;33579 B07680.77;33657 B07680.46;34099 B07680.64;34190 B07680.47;34417 B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2027613) 67108864, degreeTerms% "06779 1;06781 -1;21949 -1;22387 -1;24349 -1;24425 -1;26143 -1;26364 -1;27092 -1;27225 -1;26156 -1;26377 -1;27104 -1;27231 -1;30650 -1;30705 -1;31176 -1;31241 -1;32365 -1;32413 -1;32895 -1;32953 -1;33576 -1;33654 -1;34096 -1;34187 -1;33579 -1;33657 -1;34099 -1;34190 -1;34417 -1;34455 -1;34516 -1;34588 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06781 B07680.17;21949 B07680.78;22387 B07680.26;24349 B07680.54;24425 B07680.103;26143 B07680.68;26364 B07680.28;27092 B07680.55;27225 B07680.29;26156 B07680.75;26377 B07680.30;27104 B07680.56;27231 B07680.99;30650 B07680.69;30705 B07680.32;31176 B07680.57;31241 B07680.33;32365 B07680.79;32413 B07680.42;32895 B07680.62;32953 B07680.43;33576 B07680.72;33654 B07680.44;34096 B07680.63;34187 B07680.45;33579 B07680.77;33657 B07680.46;34099 B07680.64;34190 B07680.47;34417 B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-663297) 16777216, degreeTerms% "06779 1;06780 -1;25077 -1;25261 -1;25431 -1;25519 -1;28690 -1;28822 -1;29394 -1;29550 -1;28695 -1;28827 -1;29399 -1;29555 -1;31532 -1;31587 -1;31920 -1;31985 -1;32365 -1;32413 -1;32895 -1;32953 -1;33576 -1;33654 -1;34096 -1;34187 -1;33579 -1;33657 -1;34099 -1;34190 -1;34417 -1;34455 -1;34516 -1;34588 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06780 B07680.17;25077 B07680.80;25261 B07680.34;25431 B07680.118;25519 B07680.35;28690 B07680.70;28822 B07680.36;29394 B07680.59;29550 B07680.37;28695 B07680.76;28827 B07680.38;29399 B07680.60;29555 B07680.39;31532 B07680.71;31587 B07680.40;31920 B07680.61;31985 B07680.41;32365 B07680.79;32413 B07680.42;32895 B07680.62;32953 B07680.43;33576 B07680.72;33654 B07680.44;34096 B07680.63;34187 B07680.45;33579 B07680.77;33657 B07680.46;34099 B07680.64;34190 B07680.47;34417 B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-385307) 33554432, degreeTerms% "03207 1;03211 -1;06792 -1;08105 -1;10634 -1;11523 -1;10676 -1;11568 -1;13991 -1;14366 -1;13023 -1;14524 -1;14732 -1;15188 -1;14824 -1;15238 -1;15436 -1;15674 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03211 B07680.0;06792 B07680.91;08105 B07680.81;10634 B07680.92;11523 B07680.83;10676 B07680.93;11568 B07680.85;13991 B07680.94;14366 B07680.87;13023 B07680.3;14524 B07680.4;14732 B07680.7;15188 B07680.8;14824 B07680.95;15238 B07680.12;15436 B07680.121;15674 B07680.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (175363) 33554432, degreeTerms% "03207 1;03216 -1;06708 -1;08105 -1;10450 -1;11523 -1;10506 -1;11568 -1;13879 -1;14366 -1;12926 -1;14524 -1;14698 -1;15188 -1;14797 -1;15238 -1;15428 -1;15674 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03216 B07680.0;06708 B07680.17;08105 B07680.81;10450 B07680.82;11523 B07680.83;10506 B07680.84;11568 B07680.85;13879 B07680.86;14366 B07680.87;12926 B07680.2;14524 B07680.4;14698 B07680.6;15188 B07680.8;14797 B07680.112;15238 B07680.12;15428 B07680.14;15674 B07680.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (62407) 16777216, degreeTerms% "03207 1;03210 -1;08354 -1;10634 -1;10450 -1;11523 -1;10978 -1;13991 -1;13879 -1;14366 -1;11084 -1;14732 -1;14698 -1;15188 -1;11777 -1;15436 -1;15428 -1;15674 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03210 B07680.0;08354 B07680.97;10450 B07680.82;10634 B07680.92;11523 B07680.83;10978 B07680.98;13879 B07680.86;13991 B07680.94;14366 B07680.87;11084 B07680.5;14698 B07680.6;14732 B07680.7;15188 B07680.8;11777 B07680.122;15428 B07680.14;15436 B07680.121;15674 B07680.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-193383) 16777216, degreeTerms% "03207 1;03209 -1;08408 -1;10676 -1;10506 -1;11568 -1;10978 -1;13991 -1;13879 -1;14366 -1;11110 -1;14824 -1;14797 -1;15238 -1;11777 -1;15436 -1;15428 -1;15674 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03209 B07680.0;08408 B07680.102;10506 B07680.84;10676 B07680.93;11568 B07680.85;10978 B07680.98;13879 B07680.86;13991 B07680.94;14366 B07680.87;11110 B07680.9;14797 B07680.112;14824 B07680.95;15238 B07680.12;11777 B07680.122;15428 B07680.14;15436 B07680.121;15674 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1436277) 67108864, degreeTerms% "03207 1;03208 -1;09149 -1;13023 -1;12926 -1;14524 -1;11084 -1;14732 -1;14698 -1;15188 -1;11110 -1;14824 -1;14797 -1;15238 -1;11777 -1;15436 -1;15428 -1;15674 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03208 B07680.0;09149 B07680.1;12926 B07680.2;13023 B07680.3;14524 B07680.4;11084 B07680.5;14698 B07680.6;14732 B07680.7;15188 B07680.8;11110 B07680.9;14797 B07680.112;14824 B07680.95;15238 B07680.12;11777 B07680.122;15428 B07680.14;15436 B07680.121;15674 B07680.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-983891) 67108864, degreeTerms% "06786 1;06792 -1;16637 -1;17413 -1;18777 -1;19834 -1;18783 -1;19838 -1;23108 -1;23442 -1;22394 -1;24427 -1;26363 -1;27228 -1;26374 -1;27234 -1;30706 -1;31242 -1;25263 -1;25521 -1;28825 -1;29553 -1;28830 -1;29558 -1;31588 -1;31986 -1;32414 -1;32954 -1;33655 -1;34188 -1;33658 -1;34191 -1;34456 -1;34589 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06792 B07680.17;16637 B07680.18;17413 B07680.19;18777 B07680.20;19834 B07680.21;18783 B07680.22;19838 B07680.23;23108 B07680.24;23442 B07680.25;22394 B07680.26;24427 B07680.27;26363 B07680.28;27228 B07680.29;26374 B07680.30;27234 B07680.31;30706 B07680.32;31242 B07680.33;25263 B07680.34;25521 B07680.35;28825 B07680.36;29553 B07680.37;28830 B07680.38;29558 B07680.39;31588 B07680.40;31986 B07680.41;32414 B07680.42;32954 B07680.43;33655 B07680.44;34188 B07680.45;33658 B07680.46;34191 B07680.47;34456 B07680.48;34589 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07856
end
