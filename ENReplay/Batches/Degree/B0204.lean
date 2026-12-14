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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13056
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014
public import ENReplay.Keys.P021
public import ENReplay.Keys.P034
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P060

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5221869) 67108864, degreeTerms% "11033 1;11038 -1;19253 -1;20681 -1;21219 -1;21409 -1;27914 -1;29958 -1;33637 -1;34437 -1;27930 -1;29969 -1;33645 -1;34446 -1;33845 -1;37526 -1;40451 -1;40609 -1;35038 -1;35491 -1;36206 -1;36444 -1;39281 -1;41520 -1;42193 -1;42421 -1;39318 -1;41529 -1;42201 -1;42431 -1;40561 -1;42908 -1;43012 -1;43060 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11038 B13056.0;19253 B13056.1;20681 B13056.2;21219 B13056.3;21409 B13056.4;27914 B13056.5;29958 B13056.6;33637 B13056.7;34437 B13056.8;27930 B13056.9;29969 B13056.10;33645 B13056.11;34446 B13056.12;33845 B13056.13;37526 B13056.14;40451 B13056.15;40609 B13056.16;35038 B13056.17;35491 B13056.18;36206 B13056.19;36444 B13056.20;39281 B13056.21;41520 B13056.22;42193 B13056.23;42421 B13056.24;39318 B13056.25;41529 B13056.26;42201 B13056.27;42431 B13056.28;40561 B13056.29;42908 B13056.30;43012 B13056.31;43060 B13056.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3203675) 67108864, degreeTerms% "11033 1;11037 -1;20935 -1;21202 -1;21219 -1;21409 -1;33133 -1;33603 -1;33637 -1;34437 -1;33143 -1;33624 -1;33645 -1;34446 -1;40353 -1;40437 -1;40451 -1;40609 -1;35891 -1;36195 -1;36206 -1;36444 -1;42069 -1;42166 -1;42193 -1;42421 -1;42079 -1;42177 -1;42201 -1;42431 -1;42946 -1;43003 -1;43012 -1;43060 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11037 B13056.0;20935 B13056.33;21202 B13056.34;21219 B13056.3;21409 B13056.4;33133 B13056.35;33603 B13056.36;33637 B13056.7;34437 B13056.8;33143 B13056.37;33624 B13056.38;33645 B13056.11;34446 B13056.12;40353 B13056.39;40437 B13056.40;40451 B13056.15;40609 B13056.16;35891 B13056.41;36195 B13056.42;36206 B13056.19;36444 B13056.20;42069 B13056.43;42166 B13056.44;42193 B13056.23;42421 B13056.24;42079 B13056.45;42177 B13056.46;42201 B13056.27;42431 B13056.28;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (996737) 67108864, degreeTerms% "11033 1;11036 -1;22811 -1;27874 -1;27914 -1;29958 -1;33133 -1;33603 -1;33637 -1;34437 -1;23915 -1;33834 -1;33845 -1;37526 -1;40353 -1;40437 -1;40451 -1;40609 -1;31518 -1;39270 -1;39281 -1;41520 -1;42069 -1;42166 -1;42193 -1;42421 -1;34394 -1;40552 -1;40561 -1;42908 -1;42946 -1;43003 -1;43012 -1;43060 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11036 B13056.0;22811 B13056.49;27874 B13056.50;27914 B13056.5;29958 B13056.6;33133 B13056.35;33603 B13056.36;33637 B13056.7;34437 B13056.8;23915 B13056.51;33834 B13056.52;33845 B13056.13;37526 B13056.14;40353 B13056.39;40437 B13056.40;40451 B13056.15;40609 B13056.16;31518 B13056.53;39270 B13056.54;39281 B13056.21;41520 B13056.22;42069 B13056.43;42166 B13056.44;42193 B13056.23;42421 B13056.24;34394 B13056.55;40552 B13056.56;40561 B13056.29;42908 B13056.30;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-406675) 16777216, degreeTerms% "11033 1;11035 -1;22832 -1;27897 -1;27930 -1;29969 -1;33143 -1;33624 -1;33645 -1;34446 -1;23915 -1;33834 -1;33845 -1;37526 -1;40353 -1;40437 -1;40451 -1;40609 -1;31532 -1;39311 -1;39318 -1;41529 -1;42079 -1;42177 -1;42201 -1;42431 -1;34394 -1;40552 -1;40561 -1;42908 -1;42946 -1;43003 -1;43012 -1;43060 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11035 B13056.0;22832 B13056.57;27897 B13056.58;27930 B13056.9;29969 B13056.10;33143 B13056.37;33624 B13056.38;33645 B13056.11;34446 B13056.12;23915 B13056.51;33834 B13056.52;33845 B13056.13;37526 B13056.14;40353 B13056.39;40437 B13056.40;40451 B13056.15;40609 B13056.16;31532 B13056.59;39311 B13056.60;39318 B13056.25;41529 B13056.26;42079 B13056.45;42177 B13056.46;42201 B13056.27;42431 B13056.28;34394 B13056.55;40552 B13056.56;40561 B13056.29;42908 B13056.30;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3658151) 67108864, degreeTerms% "11033 1;11034 -1;30315 -1;35029 -1;35038 -1;35491 -1;35891 -1;36195 -1;36206 -1;36444 -1;31518 -1;39270 -1;39281 -1;41520 -1;42069 -1;42166 -1;42193 -1;42421 -1;31532 -1;39311 -1;39318 -1;41529 -1;42079 -1;42177 -1;42201 -1;42431 -1;34394 -1;40552 -1;40561 -1;42908 -1;42946 -1;43003 -1;43012 -1;43060 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11034 B13056.0;30315 B13056.61;35029 B13056.62;35038 B13056.17;35491 B13056.18;35891 B13056.41;36195 B13056.42;36206 B13056.19;36444 B13056.20;31518 B13056.53;39270 B13056.54;39281 B13056.21;41520 B13056.22;42069 B13056.43;42166 B13056.44;42193 B13056.23;42421 B13056.24;31532 B13056.59;39311 B13056.60;39318 B13056.25;41529 B13056.26;42079 B13056.45;42177 B13056.46;42201 B13056.27;42431 B13056.28;34394 B13056.55;40552 B13056.56;40561 B13056.29;42908 B13056.30;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2116251) 33554432, degreeTerms% "11040 1;11046 -1;19240 -1;20682 -1;21203 -1;21410 -1;27878 -1;29960 -1;33605 -1;34439 -1;27893 -1;29967 -1;33622 -1;34445 -1;33838 -1;37528 -1;40438 -1;40610 -1;35030 -1;35492 -1;36196 -1;36445 -1;39273 -1;41521 -1;42167 -1;42422 -1;39301 -1;41528 -1;42176 -1;42430 -1;40555 -1;42909 -1;43004 -1;43061 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11046 B13056.0;19240 B13056.63;20682 B13056.2;21203 B13056.34;21410 B13056.4;27878 B13056.50;29960 B13056.6;33605 B13056.36;34439 B13056.8;27893 B13056.58;29967 B13056.10;33622 B13056.38;34445 B13056.12;33838 B13056.52;37528 B13056.14;40438 B13056.40;40610 B13056.16;35030 B13056.62;35492 B13056.18;36196 B13056.42;36445 B13056.20;39273 B13056.54;41521 B13056.22;42167 B13056.44;42422 B13056.24;39301 B13056.60;41528 B13056.26;42176 B13056.46;42430 B13056.28;40555 B13056.56;42909 B13056.30;43004 B13056.48;43061 B13056.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1392707) 16777216, degreeTerms% "11040 1;11045 -1;19254 -1;20682 -1;21220 -1;21410 -1;27918 -1;29960 -1;33639 -1;34439 -1;27921 -1;29967 -1;33643 -1;34445 -1;33848 -1;37528 -1;40452 -1;40610 -1;35039 -1;35492 -1;36207 -1;36445 -1;39284 -1;41521 -1;42194 -1;42422 -1;39302 -1;41528 -1;42200 -1;42430 -1;40564 -1;42909 -1;43013 -1;43061 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11045 B13056.0;19254 B13056.1;20682 B13056.2;21220 B13056.3;21410 B13056.4;27918 B13056.5;29960 B13056.6;33639 B13056.7;34439 B13056.8;27921 B13056.9;29967 B13056.10;33643 B13056.11;34445 B13056.12;33848 B13056.13;37528 B13056.14;40452 B13056.15;40610 B13056.16;35039 B13056.17;35492 B13056.18;36207 B13056.19;36445 B13056.20;39284 B13056.21;41521 B13056.22;42194 B13056.23;42422 B13056.24;39302 B13056.25;41528 B13056.26;42200 B13056.27;42430 B13056.28;40564 B13056.29;42909 B13056.30;43013 B13056.31;43061 B13056.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (72227) 16777216, degreeTerms% "11040 1;11044 -1;20936 -1;21203 -1;21220 -1;21410 -1;33135 -1;33605 -1;33639 -1;34439 -1;33141 -1;33622 -1;33643 -1;34445 -1;40354 -1;40438 -1;40452 -1;40610 -1;35892 -1;36196 -1;36207 -1;36445 -1;42070 -1;42167 -1;42194 -1;42422 -1;42078 -1;42176 -1;42200 -1;42430 -1;42947 -1;43004 -1;43013 -1;43061 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11044 B13056.0;20936 B13056.64;21203 B13056.34;21220 B13056.3;21410 B13056.4;33135 B13056.35;33605 B13056.36;33639 B13056.7;34439 B13056.8;33141 B13056.37;33622 B13056.38;33643 B13056.11;34445 B13056.12;40354 B13056.39;40438 B13056.40;40452 B13056.15;40610 B13056.16;35892 B13056.65;36196 B13056.42;36207 B13056.19;36445 B13056.20;42070 B13056.43;42167 B13056.44;42194 B13056.23;42422 B13056.24;42078 B13056.45;42176 B13056.46;42200 B13056.27;42430 B13056.28;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1063881) 67108864, degreeTerms% "11040 1;11043 -1;22815 -1;27878 -1;27918 -1;29960 -1;33135 -1;33605 -1;33639 -1;34439 -1;23918 -1;33838 -1;33848 -1;37528 -1;40354 -1;40438 -1;40452 -1;40610 -1;31521 -1;39273 -1;39284 -1;41521 -1;42070 -1;42167 -1;42194 -1;42422 -1;34398 -1;40555 -1;40564 -1;42909 -1;42947 -1;43004 -1;43013 -1;43061 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11043 B13056.0;22815 B13056.49;27878 B13056.50;27918 B13056.5;29960 B13056.6;33135 B13056.35;33605 B13056.36;33639 B13056.7;34439 B13056.8;23918 B13056.51;33838 B13056.52;33848 B13056.13;37528 B13056.14;40354 B13056.39;40438 B13056.40;40452 B13056.15;40610 B13056.16;31521 B13056.66;39273 B13056.54;39284 B13056.21;41521 B13056.22;42070 B13056.43;42167 B13056.44;42194 B13056.23;42422 B13056.24;34398 B13056.55;40555 B13056.56;40564 B13056.29;42909 B13056.30;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-219527) 33554432, degreeTerms% "11040 1;11042 -1;22821 -1;27893 -1;27921 -1;29967 -1;33141 -1;33622 -1;33643 -1;34445 -1;23918 -1;33838 -1;33848 -1;37528 -1;40354 -1;40438 -1;40452 -1;40610 -1;31527 -1;39301 -1;39302 -1;41528 -1;42078 -1;42176 -1;42200 -1;42430 -1;34398 -1;40555 -1;40564 -1;42909 -1;42947 -1;43004 -1;43013 -1;43061 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11042 B13056.0;22821 B13056.57;27893 B13056.58;27921 B13056.9;29967 B13056.10;33141 B13056.37;33622 B13056.38;33643 B13056.11;34445 B13056.12;23918 B13056.51;33838 B13056.52;33848 B13056.13;37528 B13056.14;40354 B13056.39;40438 B13056.40;40452 B13056.15;40610 B13056.16;31527 B13056.67;39301 B13056.60;39302 B13056.25;41528 B13056.26;42078 B13056.45;42176 B13056.46;42200 B13056.27;42430 B13056.28;34398 B13056.55;40555 B13056.56;40564 B13056.29;42909 B13056.30;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-696495) 16777216, degreeTerms% "11040 1;11041 -1;30318 -1;35030 -1;35039 -1;35492 -1;35892 -1;36196 -1;36207 -1;36445 -1;31521 -1;39273 -1;39284 -1;41521 -1;42070 -1;42167 -1;42194 -1;42422 -1;31527 -1;39301 -1;39302 -1;41528 -1;42078 -1;42176 -1;42200 -1;42430 -1;34398 -1;40555 -1;40564 -1;42909 -1;42947 -1;43004 -1;43013 -1;43061 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11041 B13056.0;30318 B13056.61;35030 B13056.62;35039 B13056.17;35492 B13056.18;35892 B13056.65;36196 B13056.42;36207 B13056.19;36445 B13056.20;31521 B13056.66;39273 B13056.54;39284 B13056.21;41521 B13056.22;42070 B13056.43;42167 B13056.44;42194 B13056.23;42422 B13056.24;31527 B13056.67;39301 B13056.60;39302 B13056.25;41528 B13056.26;42078 B13056.45;42176 B13056.46;42200 B13056.27;42430 B13056.28;34398 B13056.55;40555 B13056.56;40564 B13056.29;42909 B13056.30;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (443763) 67108864, degreeTerms% "11047 1;11052 -1;19241 -1;20683 -1;21211 -1;21411 -1;27898 -2;29977 -2;33626 -2;34448 -2;33871 -1;37535 -1;40439 -1;40611 -1;35011 -1;35479 -1;36182 -1;36432 -1;39330 -2;41530 -2;42178 -2;42432 -2;40575 -1;42910 -1;43005 -1;43062 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11052 B13056.0;19241 B13056.63;20683 B13056.2;21211 B13056.34;21411 B13056.4;27898 B13056.50;29977 B13056.6;33626 B13056.36;34448 B13056.8;27898 B13056.58;29977 B13056.10;33626 B13056.38;34448 B13056.12;33871 B13056.52;37535 B13056.14;40439 B13056.40;40611 B13056.16;35011 B13056.62;35479 B13056.18;36182 B13056.42;36432 B13056.20;39330 B13056.54;41530 B13056.22;42178 B13056.44;42432 B13056.24;39330 B13056.60;41530 B13056.26;42178 B13056.46;42432 B13056.28;40575 B13056.56;42910 B13056.30;43005 B13056.48;43062 B13056.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-184435) 67108864, degreeTerms% "11047 1;11051 -1;19255 -1;20683 -1;21222 -1;21411 -1;27931 -2;29977 -2;33647 -2;34448 -2;33876 -1;37535 -1;40453 -1;40611 -1;35032 -1;35479 -1;36198 -1;36432 -1;39342 -2;41530 -2;42202 -2;42432 -2;40582 -1;42910 -1;43014 -1;43062 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11051 B13056.0;19255 B13056.1;20683 B13056.2;21222 B13056.3;21411 B13056.4;27931 B13056.5;29977 B13056.6;33647 B13056.7;34448 B13056.8;27931 B13056.9;29977 B13056.10;33647 B13056.11;34448 B13056.12;33876 B13056.13;37535 B13056.14;40453 B13056.15;40611 B13056.16;35032 B13056.17;35479 B13056.18;36198 B13056.19;36432 B13056.20;39342 B13056.21;41530 B13056.22;42202 B13056.23;42432 B13056.24;39342 B13056.25;41530 B13056.26;42202 B13056.27;42432 B13056.28;40582 B13056.29;42910 B13056.30;43014 B13056.31;43062 B13056.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-895289) 16777216, degreeTerms% "11047 1;11050 -1;20951 -1;21211 -1;21222 -1;21411 -1;33145 -2;33626 -2;33647 -2;34448 -2;40355 -1;40439 -1;40453 -1;40611 -1;35898 -1;36182 -1;36198 -1;36432 -1;42071 -2;42178 -2;42202 -2;42432 -2;42948 -1;43005 -1;43014 -1;43062 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11050 B13056.0;20951 B13056.33;21211 B13056.34;21222 B13056.3;21411 B13056.4;33145 B13056.35;33626 B13056.36;33647 B13056.7;34448 B13056.8;33145 B13056.37;33626 B13056.38;33647 B13056.11;34448 B13056.12;40355 B13056.39;40439 B13056.40;40453 B13056.15;40611 B13056.16;35898 B13056.41;36182 B13056.42;36198 B13056.19;36432 B13056.20;42071 B13056.43;42178 B13056.44;42202 B13056.23;42432 B13056.24;42071 B13056.68;42178 B13056.46;42202 B13056.27;42432 B13056.28;42948 B13056.47;43005 B13056.48;43014 B13056.31;43062 B13056.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (530065) 67108864, degreeTerms% "11047 1;11049 -1;22841 -1;27898 -1;27931 -1;29977 -1;33145 -1;33626 -1;33647 -1;34448 -1;23930 -1;33871 -1;33876 -1;37535 -1;40355 -1;40439 -1;40453 -1;40611 -1;31530 -1;39330 -1;39342 -1;41530 -1;42071 -1;42178 -1;42202 -1;42432 -1;34415 -1;40575 -1;40582 -1;42910 -1;42948 -1;43005 -1;43014 -1;43062 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11049 B13056.69;22841 B13056.49;27898 B13056.50;27931 B13056.5;29977 B13056.6;33145 B13056.35;33626 B13056.36;33647 B13056.7;34448 B13056.8;23930 B13056.51;33871 B13056.52;33876 B13056.13;37535 B13056.14;40355 B13056.39;40439 B13056.40;40453 B13056.15;40611 B13056.16;31530 B13056.53;39330 B13056.54;39342 B13056.21;41530 B13056.22;42071 B13056.43;42178 B13056.44;42202 B13056.23;42432 B13056.24;34415 B13056.55;40575 B13056.56;40582 B13056.29;42910 B13056.30;42948 B13056.47;43005 B13056.48;43014 B13056.31;43062 B13056.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (530065) 67108864, degreeTerms% "11047 1;11049 -1;22841 -1;27898 -1;27931 -1;29977 -1;33145 -1;33626 -1;33647 -1;34448 -1;23930 -1;33871 -1;33876 -1;37535 -1;40355 -1;40439 -1;40453 -1;40611 -1;31530 -1;39330 -1;39342 -1;41530 -1;42071 -1;42178 -1;42202 -1;42432 -1;34415 -1;40575 -1;40582 -1;42910 -1;42948 -1;43005 -1;43014 -1;43062 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-314595) 67108864, degreeTerms% "11047 1;11048 -1;30302 -1;35011 -1;35032 -1;35479 -1;35898 -1;36182 -1;36198 -1;36432 -1;31530 -2;39330 -2;39342 -2;41530 -2;42071 -2;42178 -2;42202 -2;42432 -2;34415 -1;40575 -1;40582 -1;42910 -1;42948 -1;43005 -1;43014 -1;43062 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11048 B13056.0;30302 B13056.61;35011 B13056.62;35032 B13056.17;35479 B13056.18;35898 B13056.41;36182 B13056.42;36198 B13056.19;36432 B13056.20;31530 B13056.53;39330 B13056.54;39342 B13056.21;41530 B13056.22;42071 B13056.43;42178 B13056.44;42202 B13056.23;42432 B13056.24;31530 B13056.67;39330 B13056.60;39342 B13056.25;41530 B13056.26;42071 B13056.68;42178 B13056.46;42202 B13056.27;42432 B13056.28;34415 B13056.55;40575 B13056.56;40582 B13056.29;42910 B13056.30;42948 B13056.47;43005 B13056.48;43014 B13056.31;43062 B13056.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1284343) 67108864, degreeTerms% "11053 1;11057 -1;19244 -1;20685 -1;21213 -1;21412 -1;27904 -2;29978 -2;33629 -2;34449 -2;33873 -1;37536 -1;40441 -1;40612 -1;35014 -1;35482 -1;36184 -1;36434 -1;39333 -2;41531 -2;42181 -2;42433 -2;40577 -1;42911 -1;43007 -1;43063 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11057 B13056.70;19244 B13056.63;20685 B13056.2;21213 B13056.34;21412 B13056.4;27904 B13056.50;29978 B13056.6;33629 B13056.36;34449 B13056.8;27904 B13056.58;29978 B13056.10;33629 B13056.38;34449 B13056.12;33873 B13056.52;37536 B13056.14;40441 B13056.40;40612 B13056.16;35014 B13056.62;35482 B13056.18;36184 B13056.42;36434 B13056.20;39333 B13056.54;41531 B13056.22;42181 B13056.44;42433 B13056.24;39333 B13056.60;41531 B13056.26;42181 B13056.46;42433 B13056.28;40577 B13056.56;42911 B13056.30;43007 B13056.48;43063 B13056.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1284343) 67108864, degreeTerms% "11053 1;11057 -1;19244 -1;20685 -1;21213 -1;21412 -1;27904 -2;29978 -2;33629 -2;34449 -2;33873 -1;37536 -1;40441 -1;40612 -1;35014 -1;35482 -1;36184 -1;36434 -1;39333 -2;41531 -2;42181 -2;42433 -2;40577 -1;42911 -1;43007 -1;43063 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-987233) 33554432, degreeTerms% "11053 1;11056 -1;20952 -1;21213 -2;21412 -1;33146 -2;33629 -4;34449 -2;40356 -1;40441 -2;40612 -1;35900 -1;36184 -2;36434 -1;42073 -2;42181 -4;42433 -2;42949 -1;43007 -2;43063 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11056 B13056.0;20952 B13056.33;21213 B13056.34;21213 B13056.3;21412 B13056.4;33146 B13056.35;33629 B13056.36;33629 B13056.7;34449 B13056.8;33146 B13056.37;33629 B13056.38;33629 B13056.11;34449 B13056.12;40356 B13056.39;40441 B13056.40;40441 B13056.15;40612 B13056.16;35900 B13056.41;36184 B13056.42;36184 B13056.19;36434 B13056.20;42073 B13056.43;42181 B13056.44;42181 B13056.23;42433 B13056.24;42073 B13056.68;42181 B13056.46;42181 B13056.27;42433 B13056.28;42949 B13056.47;43007 B13056.48;43007 B13056.31;43063 B13056.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1391641) 67108864, degreeTerms% "11053 1;11055 -1;22842 -1;27904 -2;29978 -1;33146 -1;33629 -2;34449 -1;23931 -1;33873 -2;37536 -1;40356 -1;40441 -2;40612 -1;31531 -1;39333 -2;41531 -1;42073 -1;42181 -2;42433 -1;34416 -1;40577 -2;42911 -1;42949 -1;43007 -2;43063 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11055 B13056.69;22842 B13056.49;27904 B13056.50;27904 B13056.5;29978 B13056.6;33146 B13056.35;33629 B13056.36;33629 B13056.7;34449 B13056.8;23931 B13056.51;33873 B13056.52;33873 B13056.13;37536 B13056.14;40356 B13056.39;40441 B13056.40;40441 B13056.15;40612 B13056.16;31531 B13056.53;39333 B13056.54;39333 B13056.21;41531 B13056.22;42073 B13056.43;42181 B13056.44;42181 B13056.23;42433 B13056.24;34416 B13056.55;40577 B13056.56;40577 B13056.29;42911 B13056.30;42949 B13056.47;43007 B13056.48;43007 B13056.31;43063 B13056.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1391641) 67108864, degreeTerms% "11053 1;11055 -1;22842 -1;27904 -2;29978 -1;33146 -1;33629 -2;34449 -1;23931 -1;33873 -2;37536 -1;40356 -1;40441 -2;40612 -1;31531 -1;39333 -2;41531 -1;42073 -1;42181 -2;42433 -1;34416 -1;40577 -2;42911 -1;42949 -1;43007 -2;43063 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2435205) 33554432, degreeTerms% "11053 1;11054 -1;30303 -1;35014 -2;35482 -1;35900 -1;36184 -2;36434 -1;31531 -2;39333 -4;41531 -2;42073 -2;42181 -4;42433 -2;34416 -1;40577 -2;42911 -1;42949 -1;43007 -2;43063 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11054 B13056.0;30303 B13056.61;35014 B13056.62;35014 B13056.17;35482 B13056.18;35900 B13056.41;36184 B13056.42;36184 B13056.19;36434 B13056.20;31531 B13056.53;39333 B13056.54;39333 B13056.21;41531 B13056.22;42073 B13056.43;42181 B13056.44;42181 B13056.23;42433 B13056.24;31531 B13056.67;39333 B13056.60;39333 B13056.25;41531 B13056.26;42073 B13056.68;42181 B13056.46;42181 B13056.27;42433 B13056.28;34416 B13056.55;40577 B13056.56;40577 B13056.29;42911 B13056.30;42949 B13056.47;43007 B13056.48;43007 B13056.31;43063 B13056.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2509255) 67108864, degreeTerms% "11058 1;11064 -1;19245 -1;20687 -1;21214 -1;21413 -1;27901 -1;29979 -1;33630 -1;34450 -1;27905 -1;29981 -1;33632 -1;34451 -1;33864 -1;37538 -1;40444 -1;40615 -1;35016 -1;35485 -1;36187 -1;36437 -1;39304 -1;41534 -1;42185 -1;42437 -1;39325 -1;41535 -1;42186 -1;42438 -1;40572 -1;42912 -1;43008 -1;43064 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11064 B13056.0;19245 B13056.63;20687 B13056.2;21214 B13056.34;21413 B13056.4;27901 B13056.50;29979 B13056.6;33630 B13056.36;34450 B13056.8;27905 B13056.58;29981 B13056.10;33632 B13056.38;34451 B13056.12;33864 B13056.52;37538 B13056.14;40444 B13056.40;40615 B13056.16;35016 B13056.62;35485 B13056.18;36187 B13056.42;36437 B13056.20;39304 B13056.54;41534 B13056.22;42185 B13056.44;42437 B13056.24;39325 B13056.60;41535 B13056.26;42186 B13056.46;42438 B13056.28;40572 B13056.56;42912 B13056.30;43008 B13056.48;43064 B13056.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15882341) 67108864, degreeTerms% "11058 1;11063 -1;19256 -1;20687 -1;21223 -1;21413 -1;27922 -1;29979 -1;33648 -1;34450 -1;27932 -1;29981 -1;33650 -1;34451 -1;33866 -1;37538 -1;40456 -1;40615 -1;35034 -1;35485 -1;36201 -1;36437 -1;39307 -1;41534 -1;42206 -1;42437 -1;39328 -1;41535 -1;42207 -1;42438 -1;40574 -1;42912 -1;43015 -1;43064 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11063 B13056.0;19256 B13056.1;20687 B13056.2;21223 B13056.3;21413 B13056.4;27922 B13056.5;29979 B13056.6;33648 B13056.7;34450 B13056.8;27932 B13056.9;29981 B13056.10;33650 B13056.11;34451 B13056.12;33866 B13056.13;37538 B13056.14;40456 B13056.15;40615 B13056.16;35034 B13056.17;35485 B13056.18;36201 B13056.19;36437 B13056.20;39307 B13056.21;41534 B13056.22;42206 B13056.23;42437 B13056.24;39328 B13056.25;41535 B13056.26;42207 B13056.27;42438 B13056.28;40574 B13056.29;42912 B13056.30;43015 B13056.31;43064 B13056.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2196249) 67108864, degreeTerms% "11058 1;11062 -1;20937 -1;21214 -1;21223 -1;21413 -1;33147 -1;33630 -1;33648 -1;34450 -1;33149 -1;33632 -1;33650 -1;34451 -1;40358 -1;40444 -1;40456 -1;40615 -1;35890 -1;36187 -1;36201 -1;36437 -1;42076 -1;42185 -1;42206 -1;42437 -1;42077 -1;42186 -1;42207 -1;42438 -1;42950 -1;43008 -1;43015 -1;43064 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11062 B13056.0;20937 B13056.33;21214 B13056.34;21223 B13056.3;21413 B13056.4;33147 B13056.35;33630 B13056.36;33648 B13056.7;34450 B13056.8;33149 B13056.37;33632 B13056.38;33650 B13056.11;34451 B13056.12;40358 B13056.39;40444 B13056.40;40456 B13056.15;40615 B13056.16;35890 B13056.41;36187 B13056.42;36201 B13056.19;36437 B13056.20;42076 B13056.43;42185 B13056.44;42206 B13056.23;42437 B13056.24;42077 B13056.68;42186 B13056.46;42207 B13056.27;42438 B13056.28;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1942339) 67108864, degreeTerms% "11058 1;11061 -1;22824 -1;27901 -1;27922 -1;29979 -1;33147 -1;33630 -1;33648 -1;34450 -1;23927 -1;33864 -1;33866 -1;37538 -1;40358 -1;40444 -1;40456 -1;40615 -1;31525 -1;39304 -1;39307 -1;41534 -1;42076 -1;42185 -1;42206 -1;42437 -1;34412 -1;40572 -1;40574 -1;42912 -1;42950 -1;43008 -1;43015 -1;43064 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11061 B13056.0;22824 B13056.49;27901 B13056.50;27922 B13056.5;29979 B13056.6;33147 B13056.35;33630 B13056.36;33648 B13056.7;34450 B13056.8;23927 B13056.51;33864 B13056.52;33866 B13056.13;37538 B13056.14;40358 B13056.39;40444 B13056.40;40456 B13056.15;40615 B13056.16;31525 B13056.53;39304 B13056.54;39307 B13056.21;41534 B13056.22;42076 B13056.43;42185 B13056.44;42206 B13056.23;42437 B13056.24;34412 B13056.55;40572 B13056.56;40574 B13056.29;42912 B13056.30;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2705587) 67108864, degreeTerms% "11058 1;11060 -1;22838 -1;27905 -1;27932 -1;29981 -1;33149 -1;33632 -1;33650 -1;34451 -1;23927 -1;33864 -1;33866 -1;37538 -1;40358 -1;40444 -1;40456 -1;40615 -1;31535 -1;39325 -1;39328 -1;41535 -1;42077 -1;42186 -1;42207 -1;42438 -1;34412 -1;40572 -1;40574 -1;42912 -1;42950 -1;43008 -1;43015 -1;43064 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11060 B13056.0;22838 B13056.57;27905 B13056.58;27932 B13056.9;29981 B13056.10;33149 B13056.37;33632 B13056.38;33650 B13056.11;34451 B13056.12;23927 B13056.51;33864 B13056.52;33866 B13056.13;37538 B13056.14;40358 B13056.39;40444 B13056.40;40456 B13056.15;40615 B13056.16;31535 B13056.67;39325 B13056.60;39328 B13056.25;41535 B13056.26;42077 B13056.68;42186 B13056.46;42207 B13056.27;42438 B13056.28;34412 B13056.55;40572 B13056.56;40574 B13056.29;42912 B13056.30;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2823603) 67108864, degreeTerms% "11058 1;11059 -1;30307 -1;35016 -1;35034 -1;35485 -1;35890 -1;36187 -1;36201 -1;36437 -1;31525 -1;39304 -1;39307 -1;41534 -1;42076 -1;42185 -1;42206 -1;42437 -1;31535 -1;39325 -1;39328 -1;41535 -1;42077 -1;42186 -1;42207 -1;42438 -1;34412 -1;40572 -1;40574 -1;42912 -1;42950 -1;43008 -1;43015 -1;43064 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11059 B13056.0;30307 B13056.61;35016 B13056.62;35034 B13056.17;35485 B13056.18;35890 B13056.41;36187 B13056.42;36201 B13056.19;36437 B13056.20;31525 B13056.53;39304 B13056.54;39307 B13056.21;41534 B13056.22;42076 B13056.43;42185 B13056.44;42206 B13056.23;42437 B13056.24;31535 B13056.67;39325 B13056.60;39328 B13056.25;41535 B13056.26;42077 B13056.68;42186 B13056.46;42207 B13056.27;42438 B13056.28;34412 B13056.55;40572 B13056.56;40574 B13056.29;42912 B13056.30;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (75459) 4194304, degreeTerms% "11065 1;11070 -1;19257 -1;20688 -1;21225 -1;21414 -1;27919 -1;29982 -1;33652 -1;34453 -1;27933 -1;29987 -1;33659 -1;34457 -1;33861 -1;37543 -1;40464 -1;40623 -1;35041 -1;35494 -1;36212 -1;36450 -1;39300 -1;41543 -1;42220 -1;42451 -1;39324 -1;41545 -1;42222 -1;42453 -1;40570 -1;42913 -1;43016 -1;43065 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11070 B13056.70;19257 B13056.63;20688 B13056.2;21225 B13056.34;21414 B13056.4;27919 B13056.50;29982 B13056.6;33652 B13056.36;34453 B13056.8;27933 B13056.58;29987 B13056.10;33659 B13056.38;34457 B13056.12;33861 B13056.52;37543 B13056.14;40464 B13056.40;40623 B13056.16;35041 B13056.62;35494 B13056.18;36212 B13056.42;36450 B13056.20;39300 B13056.54;41543 B13056.22;42220 B13056.44;42451 B13056.24;39324 B13056.60;41545 B13056.26;42222 B13056.46;42453 B13056.28;40570 B13056.56;42913 B13056.30;43016 B13056.48;43065 B13056.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (75459) 4194304, degreeTerms% "11065 1;11070 -1;19257 -1;20688 -1;21225 -1;21414 -1;27919 -1;29982 -1;33652 -1;34453 -1;27933 -1;29987 -1;33659 -1;34457 -1;33861 -1;37543 -1;40464 -1;40623 -1;35041 -1;35494 -1;36212 -1;36450 -1;39300 -1;41543 -1;42220 -1;42451 -1;39324 -1;41545 -1;42222 -1;42453 -1;40570 -1;42913 -1;43016 -1;43065 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (206119) 67108864, degreeTerms% "11065 1;11069 -1;20931 -1;21225 -2;21414 -1;33151 -1;33652 -2;34453 -1;33158 -1;33659 -2;34457 -1;40361 -1;40464 -2;40623 -1;35887 -1;36212 -2;36450 -1;42083 -1;42220 -2;42451 -1;42087 -1;42222 -2;42453 -1;42951 -1;43016 -2;43065 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11069 B13056.0;20931 B13056.33;21225 B13056.34;21225 B13056.3;21414 B13056.4;33151 B13056.35;33652 B13056.36;33652 B13056.7;34453 B13056.8;33158 B13056.37;33659 B13056.38;33659 B13056.11;34457 B13056.12;40361 B13056.39;40464 B13056.40;40464 B13056.15;40623 B13056.16;35887 B13056.41;36212 B13056.42;36212 B13056.19;36450 B13056.20;42083 B13056.43;42220 B13056.44;42220 B13056.23;42451 B13056.24;42087 B13056.68;42222 B13056.46;42222 B13056.27;42453 B13056.28;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-178727) 67108864, degreeTerms% "11065 1;11068 -1;22819 -1;27919 -2;29982 -1;33151 -1;33652 -2;34453 -1;23922 -1;33861 -2;37543 -1;40361 -1;40464 -2;40623 -1;31523 -1;39300 -2;41543 -1;42083 -1;42220 -2;42451 -1;34410 -1;40570 -2;42913 -1;42951 -1;43016 -2;43065 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11068 B13056.0;22819 B13056.49;27919 B13056.50;27919 B13056.5;29982 B13056.6;33151 B13056.35;33652 B13056.36;33652 B13056.7;34453 B13056.8;23922 B13056.51;33861 B13056.52;33861 B13056.13;37543 B13056.14;40361 B13056.39;40464 B13056.40;40464 B13056.15;40623 B13056.16;31523 B13056.53;39300 B13056.54;39300 B13056.21;41543 B13056.22;42083 B13056.43;42220 B13056.44;42220 B13056.23;42451 B13056.24;34410 B13056.55;40570 B13056.56;40570 B13056.29;42913 B13056.30;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (321989) 33554432, degreeTerms% "11065 1;11067 -1;22836 -1;27933 -2;29987 -1;33158 -1;33659 -2;34457 -1;23922 -1;33861 -2;37543 -1;40361 -1;40464 -2;40623 -1;31537 -1;39324 -2;41545 -1;42087 -1;42222 -2;42453 -1;34410 -1;40570 -2;42913 -1;42951 -1;43016 -2;43065 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11067 B13056.0;22836 B13056.57;27933 B13056.58;27933 B13056.9;29987 B13056.10;33158 B13056.37;33659 B13056.38;33659 B13056.11;34457 B13056.12;23922 B13056.51;33861 B13056.52;33861 B13056.13;37543 B13056.14;40361 B13056.39;40464 B13056.40;40464 B13056.15;40623 B13056.16;31537 B13056.59;39324 B13056.60;39324 B13056.25;41545 B13056.26;42087 B13056.68;42222 B13056.46;42222 B13056.27;42453 B13056.28;34410 B13056.55;40570 B13056.56;40570 B13056.29;42913 B13056.30;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5036379) 67108864, degreeTerms% "11065 1;11066 -1;30320 -1;35041 -2;35494 -1;35887 -1;36212 -2;36450 -1;31523 -1;39300 -2;41543 -1;42083 -1;42220 -2;42451 -1;31537 -1;39324 -2;41545 -1;42087 -1;42222 -2;42453 -1;34410 -1;40570 -2;42913 -1;42951 -1;43016 -2;43065 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11066 B13056.0;30320 B13056.61;35041 B13056.62;35041 B13056.17;35494 B13056.18;35887 B13056.41;36212 B13056.42;36212 B13056.19;36450 B13056.20;31523 B13056.53;39300 B13056.54;39300 B13056.21;41543 B13056.22;42083 B13056.43;42220 B13056.44;42220 B13056.23;42451 B13056.24;31537 B13056.59;39324 B13056.60;39324 B13056.25;41545 B13056.26;42087 B13056.68;42222 B13056.46;42222 B13056.27;42453 B13056.28;34410 B13056.55;40570 B13056.56;40570 B13056.29;42913 B13056.30;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-19785) 4194304, degreeTerms% "11071 1;11075 -1;19258 -1;20689 -1;21226 -1;21415 -1;27923 -2;29984 -2;33654 -2;34455 -2;33862 -1;37544 -1;40465 -1;40624 -1;35042 -1;35495 -1;36213 -1;36451 -1;39303 -2;41544 -2;42221 -2;42452 -2;40571 -1;42914 -1;43017 -1;43066 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11075 B13056.70;19258 B13056.63;20689 B13056.2;21226 B13056.34;21415 B13056.4;27923 B13056.50;29984 B13056.6;33654 B13056.36;34455 B13056.8;27923 B13056.58;29984 B13056.10;33654 B13056.38;34455 B13056.12;33862 B13056.52;37544 B13056.14;40465 B13056.40;40624 B13056.16;35042 B13056.62;35495 B13056.18;36213 B13056.42;36451 B13056.20;39303 B13056.54;41544 B13056.22;42221 B13056.44;42452 B13056.24;39303 B13056.60;41544 B13056.26;42221 B13056.46;42452 B13056.28;40571 B13056.56;42914 B13056.30;43017 B13056.48;43066 B13056.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-19785) 4194304, degreeTerms% "11071 1;11075 -1;19258 -1;20689 -1;21226 -1;21415 -1;27923 -2;29984 -2;33654 -2;34455 -2;33862 -1;37544 -1;40465 -1;40624 -1;35042 -1;35495 -1;36213 -1;36451 -1;39303 -2;41544 -2;42221 -2;42452 -2;40571 -1;42914 -1;43017 -1;43066 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-305389) 16777216, degreeTerms% "11071 1;11074 -1;20932 -1;21226 -2;21415 -1;33153 -2;33654 -4;34455 -2;40362 -1;40465 -2;40624 -1;35888 -1;36213 -2;36451 -1;42084 -2;42221 -4;42452 -2;42952 -1;43017 -2;43066 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11074 B13056.0;20932 B13056.33;21226 B13056.34;21226 B13056.3;21415 B13056.4;33153 B13056.35;33654 B13056.36;33654 B13056.7;34455 B13056.8;33153 B13056.37;33654 B13056.38;33654 B13056.11;34455 B13056.12;40362 B13056.39;40465 B13056.40;40465 B13056.15;40624 B13056.16;35888 B13056.41;36213 B13056.42;36213 B13056.19;36451 B13056.20;42084 B13056.43;42221 B13056.44;42221 B13056.23;42452 B13056.24;42084 B13056.68;42221 B13056.46;42221 B13056.27;42452 B13056.28;42952 B13056.47;43017 B13056.48;43017 B13056.31;43066 B13056.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2276179) 67108864, degreeTerms% "11071 1;11073 -1;22822 -1;27923 -2;29984 -1;33153 -1;33654 -2;34455 -1;23924 -1;33862 -2;37544 -1;40362 -1;40465 -2;40624 -1;31528 -1;39303 -2;41544 -1;42084 -1;42221 -2;42452 -1;34411 -1;40571 -2;42914 -1;42952 -1;43017 -2;43066 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11073 B13056.69;22822 B13056.49;27923 B13056.50;27923 B13056.5;29984 B13056.6;33153 B13056.35;33654 B13056.36;33654 B13056.7;34455 B13056.8;23924 B13056.51;33862 B13056.52;33862 B13056.13;37544 B13056.14;40362 B13056.39;40465 B13056.40;40465 B13056.15;40624 B13056.16;31528 B13056.53;39303 B13056.54;39303 B13056.21;41544 B13056.22;42084 B13056.43;42221 B13056.44;42221 B13056.23;42452 B13056.24;34411 B13056.55;40571 B13056.56;40571 B13056.29;42914 B13056.30;42952 B13056.47;43017 B13056.48;43017 B13056.31;43066 B13056.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2276179) 67108864, degreeTerms% "11071 1;11073 -1;22822 -1;27923 -2;29984 -1;33153 -1;33654 -2;34455 -1;23924 -1;33862 -2;37544 -1;40362 -1;40465 -2;40624 -1;31528 -1;39303 -2;41544 -1;42084 -1;42221 -2;42452 -1;34411 -1;40571 -2;42914 -1;42952 -1;43017 -2;43066 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1444325) 67108864, degreeTerms% "11071 1;11072 -1;30321 -1;35042 -2;35495 -1;35888 -1;36213 -2;36451 -1;31528 -2;39303 -4;41544 -2;42084 -2;42221 -4;42452 -2;34411 -1;40571 -2;42914 -1;42952 -1;43017 -2;43066 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11072 B13056.0;30321 B13056.61;35042 B13056.62;35042 B13056.17;35495 B13056.18;35888 B13056.41;36213 B13056.42;36213 B13056.19;36451 B13056.20;31528 B13056.53;39303 B13056.54;39303 B13056.21;41544 B13056.22;42084 B13056.43;42221 B13056.44;42221 B13056.23;42452 B13056.24;31528 B13056.67;39303 B13056.60;39303 B13056.25;41544 B13056.26;42084 B13056.68;42221 B13056.46;42221 B13056.27;42452 B13056.28;34411 B13056.55;40571 B13056.56;40571 B13056.29;42914 B13056.30;42952 B13056.47;43017 B13056.48;43017 B13056.31;43066 B13056.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1212049) 67108864, degreeTerms% "11076 1;11081 -1;19259 -1;20690 -1;21187 -1;21416 -1;27986 -2;30079 -2;33662 -2;34460 -2;35740 -1;37717 -1;40466 -1;40703 -1;35045 -1;35498 -1;36165 -1;36454 -1;41174 -2;41650 -2;42223 -2;42574 -2;42383 -1;42963 -1;43094 -1;43242 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11081 B13056.71;19259 B13056.72;20690 B13056.73;21187 B13056.74;21416 B13056.75;27986 B13056.76;30079 B13056.77;33662 B13056.78;34460 B13056.79;27986 B13056.80;30079 B13056.81;33662 B13056.82;34460 B13056.83;35740 B13056.84;37717 B13056.85;40466 B13056.86;40703 B13056.87;35045 B13056.88;35498 B13056.89;36165 B13056.90;36454 B13056.91;41174 B13056.92;41650 B13056.93;42223 B13056.94;42574 B13056.95;41174 B13056.96;41650 B13056.97;42223 B13056.98;42574 B13056.99;42383 B13056.100;42963 B13056.101;43094 B13056.102;43242 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-478887) 16777216, degreeTerms% "11076 1;11080 -1;19747 -1;20690 -1;21289 -1;21416 -1;29248 -2;30079 -2;34068 -2;34460 -2;37557 -1;37717 -1;40625 -1;40703 -1;35274 -1;35498 -1;36267 -1;36454 -1;41546 -2;41650 -2;42454 -2;42574 -2;42915 -1;42963 -1;43166 -1;43242 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11080 B13056.71;19747 B13056.104;20690 B13056.73;21289 B13056.105;21416 B13056.75;29248 B13056.106;30079 B13056.77;34068 B13056.107;34460 B13056.79;29248 B13056.108;30079 B13056.81;34068 B13056.109;34460 B13056.83;37557 B13056.110;37717 B13056.85;40625 B13056.111;40703 B13056.87;35274 B13056.112;35498 B13056.89;36267 B13056.113;36454 B13056.91;41546 B13056.114;41650 B13056.93;42454 B13056.115;42574 B13056.95;41546 B13056.116;41650 B13056.97;42454 B13056.117;42574 B13056.99;42915 B13056.118;42963 B13056.101;43166 B13056.119;43242 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1003701) 67108864, degreeTerms% "11076 1;11079 -1;20823 -1;21187 -1;21289 -1;21416 -1;33161 -2;33662 -2;34068 -2;34460 -2;40365 -1;40466 -1;40625 -1;40703 -1;35684 -1;36165 -1;36267 -1;36454 -1;42089 -2;42223 -2;42454 -2;42574 -2;43067 -1;43094 -1;43166 -1;43242 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11079 B13056.71;20823 B13056.120;21187 B13056.74;21289 B13056.105;21416 B13056.75;33161 B13056.121;33662 B13056.78;34068 B13056.107;34460 B13056.79;33161 B13056.122;33662 B13056.82;34068 B13056.109;34460 B13056.83;40365 B13056.123;40466 B13056.86;40625 B13056.111;40703 B13056.87;35684 B13056.124;36165 B13056.90;36267 B13056.113;36454 B13056.91;42089 B13056.125;42223 B13056.94;42454 B13056.115;42574 B13056.95;42089 B13056.126;42223 B13056.98;42454 B13056.117;42574 B13056.99;43067 B13056.127;43094 B13056.102;43166 B13056.119;43242 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-311383) 67108864, degreeTerms% "11076 1;11078 -1;26151 -1;27986 -1;29248 -1;30079 -1;33161 -1;33662 -1;34068 -1;34460 -1;29939 -1;35740 -1;37557 -1;37717 -1;40365 -1;40466 -1;40625 -1;40703 -1;33583 -1;41174 -1;41546 -1;41650 -1;42089 -1;42223 -1;42454 -1;42574 -1;36415 -1;42383 -1;42915 -1;42963 -1;43067 -1;43094 -1;43166 -1;43242 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11078 B13056.128;26151 B13056.129;27986 B13056.76;29248 B13056.106;30079 B13056.77;33161 B13056.121;33662 B13056.78;34068 B13056.107;34460 B13056.79;29939 B13056.130;35740 B13056.84;37557 B13056.110;37717 B13056.85;40365 B13056.123;40466 B13056.86;40625 B13056.111;40703 B13056.87;33583 B13056.131;41174 B13056.92;41546 B13056.114;41650 B13056.93;42089 B13056.125;42223 B13056.94;42454 B13056.115;42574 B13056.95;36415 B13056.132;42383 B13056.100;42915 B13056.118;42963 B13056.101;43067 B13056.127;43094 B13056.102;43166 B13056.119;43242 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-311383) 67108864, degreeTerms% "11076 1;11078 -1;26151 -1;27986 -1;29248 -1;30079 -1;33161 -1;33662 -1;34068 -1;34460 -1;29939 -1;35740 -1;37557 -1;37717 -1;40365 -1;40466 -1;40625 -1;40703 -1;33583 -1;41174 -1;41546 -1;41650 -1;42089 -1;42223 -1;42454 -1;42574 -1;36415 -1;42383 -1;42915 -1;42963 -1;43067 -1;43094 -1;43166 -1;43242 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2683281) 67108864, degreeTerms% "11076 1;11077 -1;30518 -1;35045 -1;35274 -1;35498 -1;35684 -1;36165 -1;36267 -1;36454 -1;33583 -2;41174 -2;41546 -2;41650 -2;42089 -2;42223 -2;42454 -2;42574 -2;36415 -1;42383 -1;42915 -1;42963 -1;43067 -1;43094 -1;43166 -1;43242 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11077 B13056.71;30518 B13056.133;35045 B13056.88;35274 B13056.112;35498 B13056.89;35684 B13056.124;36165 B13056.90;36267 B13056.113;36454 B13056.91;33583 B13056.131;41174 B13056.92;41546 B13056.114;41650 B13056.93;42089 B13056.125;42223 B13056.94;42454 B13056.115;42574 B13056.95;33583 B13056.134;41174 B13056.96;41546 B13056.116;41650 B13056.97;42089 B13056.126;42223 B13056.98;42454 B13056.117;42574 B13056.99;36415 B13056.132;42383 B13056.100;42915 B13056.118;42963 B13056.101;43067 B13056.127;43094 B13056.102;43166 B13056.119;43242 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-332963) 67108864, degreeTerms% "11082 1;11088 -1;19260 -1;20691 -1;21188 -1;21417 -1;27967 -1;30068 -1;33663 -1;34461 -1;27977 -1;30080 -1;33665 -1;34462 -1;35729 -1;37699 -1;40468 -1;40704 -1;35048 -1;35500 -1;36168 -1;36457 -1;41147 -1;41651 -1;42225 -1;42575 -1;41169 -1;41652 -1;42227 -1;42576 -1;42344 -1;42964 -1;43095 -1;43243 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11088 B13056.71;19260 B13056.72;20691 B13056.73;21188 B13056.74;21417 B13056.75;27967 B13056.76;30068 B13056.77;33663 B13056.78;34461 B13056.79;27977 B13056.80;30080 B13056.81;33665 B13056.82;34462 B13056.83;35729 B13056.84;37699 B13056.85;40468 B13056.86;40704 B13056.87;35048 B13056.88;35500 B13056.89;36168 B13056.90;36457 B13056.91;41147 B13056.92;41651 B13056.93;42225 B13056.94;42575 B13056.95;41169 B13056.135;41652 B13056.97;42227 B13056.98;42576 B13056.99;42344 B13056.100;42964 B13056.101;43095 B13056.102;43243 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2310475) 67108864, degreeTerms% "11082 1;11087 -1;19748 -1;20691 -1;21290 -1;21417 -1;29242 -1;30068 -1;34069 -1;34461 -1;29249 -1;30080 -1;34070 -1;34462 -1;37547 -1;37699 -1;40626 -1;40704 -1;35276 -1;35500 -1;36269 -1;36457 -1;41547 -1;41651 -1;42455 -1;42575 -1;41548 -1;41652 -1;42456 -1;42576 -1;42916 -1;42964 -1;43167 -1;43243 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11087 B13056.71;19748 B13056.104;20691 B13056.73;21290 B13056.105;21417 B13056.75;29242 B13056.106;30068 B13056.77;34069 B13056.107;34461 B13056.79;29249 B13056.108;30080 B13056.81;34070 B13056.109;34462 B13056.83;37547 B13056.110;37699 B13056.85;40626 B13056.111;40704 B13056.87;35276 B13056.112;35500 B13056.89;36269 B13056.113;36457 B13056.91;41547 B13056.114;41651 B13056.93;42455 B13056.115;42575 B13056.95;41548 B13056.116;41652 B13056.97;42456 B13056.117;42576 B13056.99;42916 B13056.118;42964 B13056.101;43167 B13056.119;43243 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3123) 524288, degreeTerms% "11082 1;11086 -1;20826 -1;21188 -1;21290 -1;21417 -1;33162 -1;33663 -1;34069 -1;34461 -1;33163 -1;33665 -1;34070 -1;34462 -1;40366 -1;40468 -1;40626 -1;40704 -1;35688 -1;36168 -1;36269 -1;36457 -1;42090 -1;42225 -1;42455 -1;42575 -1;42092 -1;42227 -1;42456 -1;42576 -1;43068 -1;43095 -1;43167 -1;43243 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11086 B13056.71;20826 B13056.120;21188 B13056.74;21290 B13056.105;21417 B13056.75;33162 B13056.121;33663 B13056.78;34069 B13056.107;34461 B13056.79;33163 B13056.122;33665 B13056.82;34070 B13056.109;34462 B13056.83;40366 B13056.123;40468 B13056.86;40626 B13056.111;40704 B13056.87;35688 B13056.124;36168 B13056.90;36269 B13056.113;36457 B13056.91;42090 B13056.125;42225 B13056.94;42455 B13056.115;42575 B13056.95;42092 B13056.126;42227 B13056.98;42456 B13056.117;42576 B13056.99;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-27735) 67108864, degreeTerms% "11082 1;11085 -1;26112 -1;27967 -1;29242 -1;30068 -1;33162 -1;33663 -1;34069 -1;34461 -1;29913 -1;35729 -1;37547 -1;37699 -1;40366 -1;40468 -1;40626 -1;40704 -1;33528 -1;41147 -1;41547 -1;41651 -1;42090 -1;42225 -1;42455 -1;42575 -1;36393 -1;42344 -1;42916 -1;42964 -1;43068 -1;43095 -1;43167 -1;43243 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11085 B13056.71;26112 B13056.129;27967 B13056.76;29242 B13056.106;30068 B13056.77;33162 B13056.121;33663 B13056.78;34069 B13056.107;34461 B13056.79;29913 B13056.130;35729 B13056.84;37547 B13056.110;37699 B13056.85;40366 B13056.123;40468 B13056.86;40626 B13056.111;40704 B13056.87;33528 B13056.131;41147 B13056.92;41547 B13056.114;41651 B13056.93;42090 B13056.125;42225 B13056.94;42455 B13056.115;42575 B13056.95;36393 B13056.132;42344 B13056.100;42916 B13056.118;42964 B13056.101;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (47617) 67108864, degreeTerms% "11082 1;11084 -1;26142 -1;27977 -1;29249 -1;30080 -1;33163 -1;33665 -1;34070 -1;34462 -1;29913 -1;35729 -1;37547 -1;37699 -1;40366 -1;40468 -1;40626 -1;40704 -1;33577 -1;41169 -1;41548 -1;41652 -1;42092 -1;42227 -1;42456 -1;42576 -1;36393 -1;42344 -1;42916 -1;42964 -1;43068 -1;43095 -1;43167 -1;43243 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11084 B13056.71;26142 B13056.136;27977 B13056.80;29249 B13056.108;30080 B13056.81;33163 B13056.122;33665 B13056.82;34070 B13056.109;34462 B13056.83;29913 B13056.130;35729 B13056.84;37547 B13056.110;37699 B13056.85;40366 B13056.123;40468 B13056.86;40626 B13056.111;40704 B13056.87;33577 B13056.134;41169 B13056.135;41548 B13056.116;41652 B13056.97;42092 B13056.126;42227 B13056.98;42456 B13056.117;42576 B13056.99;36393 B13056.132;42344 B13056.100;42916 B13056.118;42964 B13056.101;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (177359) 4194304, degreeTerms% "11082 1;11083 -1;30509 -1;35048 -1;35276 -1;35500 -1;35688 -1;36168 -1;36269 -1;36457 -1;33528 -1;41147 -1;41547 -1;41651 -1;42090 -1;42225 -1;42455 -1;42575 -1;33577 -1;41169 -1;41548 -1;41652 -1;42092 -1;42227 -1;42456 -1;42576 -1;36393 -1;42344 -1;42916 -1;42964 -1;43068 -1;43095 -1;43167 -1;43243 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11083 B13056.71;30509 B13056.133;35048 B13056.88;35276 B13056.112;35500 B13056.89;35688 B13056.124;36168 B13056.90;36269 B13056.113;36457 B13056.91;33528 B13056.131;41147 B13056.92;41547 B13056.114;41651 B13056.93;42090 B13056.125;42225 B13056.94;42455 B13056.115;42575 B13056.95;33577 B13056.134;41169 B13056.135;41548 B13056.116;41652 B13056.97;42092 B13056.126;42227 B13056.98;42456 B13056.117;42576 B13056.99;36393 B13056.132;42344 B13056.100;42916 B13056.118;42964 B13056.101;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (462863) 67108864, degreeTerms% "11089 1;11094 -1;19261 -1;20692 -1;21189 -1;21418 -1;27987 -2;30082 -2;33666 -2;34463 -2;35736 -1;37718 -1;40469 -1;40705 -1;35046 -1;35499 -1;36166 -1;36456 -1;41168 -2;41653 -2;42226 -2;42577 -2;42376 -1;42965 -1;43096 -1;43244 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11094 B13056.71;19261 B13056.72;20692 B13056.73;21189 B13056.74;21418 B13056.75;27987 B13056.76;30082 B13056.77;33666 B13056.78;34463 B13056.79;27987 B13056.80;30082 B13056.81;33666 B13056.82;34463 B13056.83;35736 B13056.84;37718 B13056.85;40469 B13056.86;40705 B13056.87;35046 B13056.88;35499 B13056.89;36166 B13056.90;36456 B13056.91;41168 B13056.92;41653 B13056.93;42226 B13056.94;42577 B13056.95;41168 B13056.96;41653 B13056.97;42226 B13056.98;42577 B13056.99;42376 B13056.100;42965 B13056.101;43096 B13056.102;43244 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (756361) 67108864, degreeTerms% "11089 1;11093 -1;19749 -1;20692 -1;21291 -1;21418 -1;29250 -2;30082 -2;34071 -2;34463 -2;37558 -1;37718 -1;40627 -1;40705 -1;35275 -1;35499 -1;36268 -1;36456 -1;41549 -2;41653 -2;42457 -2;42577 -2;42917 -1;42965 -1;43168 -1;43244 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11093 B13056.71;19749 B13056.104;20692 B13056.73;21291 B13056.105;21418 B13056.75;29250 B13056.106;30082 B13056.77;34071 B13056.107;34463 B13056.79;29250 B13056.108;30082 B13056.81;34071 B13056.109;34463 B13056.83;37558 B13056.110;37718 B13056.85;40627 B13056.111;40705 B13056.87;35275 B13056.112;35499 B13056.89;36268 B13056.113;36456 B13056.91;41549 B13056.114;41653 B13056.93;42457 B13056.115;42577 B13056.95;41549 B13056.116;41653 B13056.97;42457 B13056.117;42577 B13056.99;42917 B13056.118;42965 B13056.101;43168 B13056.119;43244 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-303567) 67108864, degreeTerms% "11089 1;11092 -1;20827 -1;21189 -1;21291 -1;21418 -1;33164 -2;33666 -2;34071 -2;34463 -2;40367 -1;40469 -1;40627 -1;40705 -1;35687 -1;36166 -1;36268 -1;36456 -1;42091 -2;42226 -2;42457 -2;42577 -2;43069 -1;43096 -1;43168 -1;43244 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11092 B13056.71;20827 B13056.120;21189 B13056.74;21291 B13056.105;21418 B13056.75;33164 B13056.121;33666 B13056.78;34071 B13056.107;34463 B13056.79;33164 B13056.122;33666 B13056.82;34071 B13056.109;34463 B13056.83;40367 B13056.123;40469 B13056.86;40627 B13056.111;40705 B13056.87;35687 B13056.124;36166 B13056.90;36268 B13056.113;36456 B13056.91;42091 B13056.125;42226 B13056.94;42457 B13056.115;42577 B13056.95;42091 B13056.126;42226 B13056.98;42457 B13056.117;42577 B13056.99;43069 B13056.127;43096 B13056.102;43168 B13056.119;43244 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (336145) 16777216, degreeTerms% "11089 1;11091 -1;26147 -1;27987 -1;29250 -1;30082 -1;33164 -1;33666 -1;34071 -1;34463 -1;29937 -1;35736 -1;37558 -1;37718 -1;40367 -1;40469 -1;40627 -1;40705 -1;33562 -1;41168 -1;41549 -1;41653 -1;42091 -1;42226 -1;42457 -1;42577 -1;36411 -1;42376 -1;42917 -1;42965 -1;43069 -1;43096 -1;43168 -1;43244 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11091 B13056.128;26147 B13056.129;27987 B13056.76;29250 B13056.106;30082 B13056.77;33164 B13056.121;33666 B13056.78;34071 B13056.107;34463 B13056.79;29937 B13056.130;35736 B13056.84;37558 B13056.110;37718 B13056.85;40367 B13056.123;40469 B13056.86;40627 B13056.111;40705 B13056.87;33562 B13056.131;41168 B13056.92;41549 B13056.114;41653 B13056.93;42091 B13056.125;42226 B13056.94;42457 B13056.115;42577 B13056.95;36411 B13056.132;42376 B13056.100;42917 B13056.118;42965 B13056.101;43069 B13056.127;43096 B13056.102;43168 B13056.119;43244 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (336145) 16777216, degreeTerms% "11089 1;11091 -1;26147 -1;27987 -1;29250 -1;30082 -1;33164 -1;33666 -1;34071 -1;34463 -1;29937 -1;35736 -1;37558 -1;37718 -1;40367 -1;40469 -1;40627 -1;40705 -1;33562 -1;41168 -1;41549 -1;41653 -1;42091 -1;42226 -1;42457 -1;42577 -1;36411 -1;42376 -1;42917 -1;42965 -1;43069 -1;43096 -1;43168 -1;43244 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-40713) 4194304, degreeTerms% "11089 1;11090 -1;30491 -1;35046 -1;35275 -1;35499 -1;35687 -1;36166 -1;36268 -1;36456 -1;33562 -2;41168 -2;41549 -2;41653 -2;42091 -2;42226 -2;42457 -2;42577 -2;36411 -1;42376 -1;42917 -1;42965 -1;43069 -1;43096 -1;43168 -1;43244 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11090 B13056.71;30491 B13056.133;35046 B13056.88;35275 B13056.112;35499 B13056.89;35687 B13056.124;36166 B13056.90;36268 B13056.113;36456 B13056.91;33562 B13056.131;41168 B13056.92;41549 B13056.114;41653 B13056.93;42091 B13056.125;42226 B13056.94;42457 B13056.115;42577 B13056.95;33562 B13056.134;41168 B13056.96;41549 B13056.116;41653 B13056.97;42091 B13056.126;42226 B13056.98;42457 B13056.117;42577 B13056.99;36411 B13056.132;42376 B13056.100;42917 B13056.118;42965 B13056.101;43069 B13056.127;43096 B13056.102;43168 B13056.119;43244 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-324851) 16777216, degreeTerms% "11095 1;11101 -1;19263 -1;20693 -1;21193 -1;21419 -1;27989 -1;30083 -1;33667 -1;34464 -1;27992 -1;30084 -1;33668 -1;34465 -1;35742 -1;37719 -1;40470 -1;40707 -1;35050 -1;35502 -1;36172 -1;36460 -1;41153 -1;41655 -1;42228 -1;42579 -1;41178 -1;41656 -1;42230 -1;42580 -1;42364 -1;42969 -1;43100 -1;43245 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11101 B13056.71;19263 B13056.72;20693 B13056.73;21193 B13056.74;21419 B13056.75;27989 B13056.76;30083 B13056.77;33667 B13056.78;34464 B13056.79;27992 B13056.80;30084 B13056.81;33668 B13056.82;34465 B13056.83;35742 B13056.84;37719 B13056.85;40470 B13056.86;40707 B13056.87;35050 B13056.88;35502 B13056.89;36172 B13056.90;36460 B13056.91;41153 B13056.92;41655 B13056.93;42228 B13056.94;42579 B13056.95;41178 B13056.96;41656 B13056.97;42230 B13056.98;42580 B13056.99;42364 B13056.100;42969 B13056.101;43100 B13056.102;43245 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-947305) 67108864, degreeTerms% "11095 1;11100 -1;19730 -1;20693 -1;21278 -1;21419 -1;29208 -1;30083 -1;34030 -1;34464 -1;29218 -1;30084 -1;34051 -1;34465 -1;37551 -1;37719 -1;40629 -1;40707 -1;35267 -1;35502 -1;36262 -1;36460 -1;41551 -1;41655 -1;42459 -1;42579 -1;41552 -1;41656 -1;42460 -1;42580 -1;42919 -1;42969 -1;43169 -1;43245 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11100 B13056.71;19730 B13056.104;20693 B13056.73;21278 B13056.105;21419 B13056.75;29208 B13056.106;30083 B13056.77;34030 B13056.107;34464 B13056.79;29218 B13056.108;30084 B13056.81;34051 B13056.109;34465 B13056.83;37551 B13056.137;37719 B13056.85;40629 B13056.111;40707 B13056.87;35267 B13056.112;35502 B13056.89;36262 B13056.113;36460 B13056.91;41551 B13056.114;41655 B13056.93;42459 B13056.115;42579 B13056.95;41552 B13056.116;41656 B13056.97;42460 B13056.117;42580 B13056.99;42919 B13056.118;42969 B13056.101;43169 B13056.119;43245 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-617427) 33554432, degreeTerms% "11095 1;11099 -1;20828 -1;21193 -1;21278 -1;21419 -1;33165 -1;33667 -1;34030 -1;34464 -1;33166 -1;33668 -1;34051 -1;34465 -1;40368 -1;40470 -1;40629 -1;40707 -1;35690 -1;36172 -1;36262 -1;36460 -1;42093 -1;42228 -1;42459 -1;42579 -1;42095 -1;42230 -1;42460 -1;42580 -1;43073 -1;43100 -1;43169 -1;43245 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11099 B13056.71;20828 B13056.120;21193 B13056.74;21278 B13056.105;21419 B13056.75;33165 B13056.121;33667 B13056.78;34030 B13056.107;34464 B13056.79;33166 B13056.122;33668 B13056.82;34051 B13056.109;34465 B13056.83;40368 B13056.123;40470 B13056.86;40629 B13056.111;40707 B13056.87;35690 B13056.124;36172 B13056.90;36262 B13056.113;36460 B13056.91;42093 B13056.125;42228 B13056.94;42459 B13056.115;42579 B13056.95;42095 B13056.126;42230 B13056.98;42460 B13056.117;42580 B13056.99;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1463181) 67108864, degreeTerms% "11095 1;11098 -1;26121 -1;27989 -1;29208 -1;30083 -1;33165 -1;33667 -1;34030 -1;34464 -1;29922 -1;35742 -1;37551 -1;37719 -1;40368 -1;40470 -1;40629 -1;40707 -1;33547 -1;41153 -1;41551 -1;41655 -1;42093 -1;42228 -1;42459 -1;42579 -1;36408 -1;42364 -1;42919 -1;42969 -1;43073 -1;43100 -1;43169 -1;43245 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11098 B13056.71;26121 B13056.129;27989 B13056.76;29208 B13056.106;30083 B13056.77;33165 B13056.121;33667 B13056.78;34030 B13056.107;34464 B13056.79;29922 B13056.130;35742 B13056.84;37551 B13056.137;37719 B13056.85;40368 B13056.123;40470 B13056.86;40629 B13056.111;40707 B13056.87;33547 B13056.131;41153 B13056.92;41551 B13056.114;41655 B13056.93;42093 B13056.125;42228 B13056.94;42459 B13056.115;42579 B13056.95;36408 B13056.132;42364 B13056.100;42919 B13056.118;42969 B13056.101;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1428119) 67108864, degreeTerms% "11095 1;11097 -1;26152 -1;27992 -1;29218 -1;30084 -1;33166 -1;33668 -1;34051 -1;34465 -1;29922 -1;35742 -1;37551 -1;37719 -1;40368 -1;40470 -1;40629 -1;40707 -1;33582 -1;41178 -1;41552 -1;41656 -1;42095 -1;42230 -1;42460 -1;42580 -1;36408 -1;42364 -1;42919 -1;42969 -1;43073 -1;43100 -1;43169 -1;43245 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11097 B13056.71;26152 B13056.136;27992 B13056.80;29218 B13056.108;30084 B13056.81;33166 B13056.122;33668 B13056.82;34051 B13056.109;34465 B13056.83;29922 B13056.130;35742 B13056.84;37551 B13056.137;37719 B13056.85;40368 B13056.123;40470 B13056.86;40629 B13056.111;40707 B13056.87;33582 B13056.134;41178 B13056.96;41552 B13056.116;41656 B13056.97;42095 B13056.126;42230 B13056.98;42460 B13056.117;42580 B13056.99;36408 B13056.132;42364 B13056.100;42919 B13056.118;42969 B13056.101;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13104
end
