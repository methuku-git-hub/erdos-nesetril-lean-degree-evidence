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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09408
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P016

@[expose] public section

/- ENReplay.Batches.Degree.B0148 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2378151) 67108864, degreeTerms% "08028 1;08033 -1;17361 -1;17617 -1;20443 -1;20642 -1;20513 -1;20749 -1;23991 -1;24086 -1;25399 -1;25571 -1;29321 -1;29634 -1;30043 -1;30216 -1;34168 -1;34364 -1;25410 -1;25572 -1;29322 -1;29635 -1;30052 -1;30217 -1;34169 -1;34365 -1;35331 -1;35443 -1;36077 -1;36130 -1;36326 -1;36375 -1;36623 -1;36673 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08033 B09408.0;17361 B09408.62;17617 B09408.58;20443 B09408.63;20642 B09408.60;20513 B09408.3;20749 B09408.4;23991 B09408.64;24086 B09408.8;25399 B09408.65;25571 B09408.36;29321 B09408.39;29634 B09408.40;30043 B09408.75;30216 B09408.12;34168 B09408.15;34364 B09408.16;25410 B09408.66;25572 B09408.52;29322 B09408.55;29635 B09408.56;30052 B09408.74;30217 B09408.20;34169 B09408.23;34365 B09408.24;35331 B09408.43;35443 B09408.44;36077 B09408.47;36130 B09408.48;36326 B09408.27;36375 B09408.28;36623 B09408.31;36673 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1980033) 33554432, degreeTerms% "08028 1;08032 -1;19480 -1;19994 -1;20443 -1;20642 -1;23761 -1;23902 -1;23991 -1;24086 -1;27916 -1;28062 -1;29321 -1;29634 -1;33635 -1;33804 -1;34168 -1;34364 -1;27917 -1;28063 -1;29322 -1;29635 -1;33636 -1;33805 -1;34169 -1;34365 -1;35808 -1;35853 -1;36077 -1;36130 -1;36509 -1;36581 -1;36623 -1;36673 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08032 B09408.0;19480 B09408.67;19994 B09408.59;20443 B09408.63;20642 B09408.60;23761 B09408.5;23902 B09408.6;23991 B09408.64;24086 B09408.8;27916 B09408.37;28062 B09408.61;29321 B09408.39;29634 B09408.40;33635 B09408.13;33804 B09408.14;34168 B09408.15;34364 B09408.16;27917 B09408.53;28063 B09408.54;29322 B09408.55;29635 B09408.56;33636 B09408.21;33805 B09408.22;34169 B09408.23;34365 B09408.24;35808 B09408.45;35853 B09408.46;36077 B09408.47;36130 B09408.48;36509 B09408.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-798669) 16777216, degreeTerms% "08028 1;08031 -1;20093 -1;20352 -1;20513 -1;20749 -1;23761 -1;23902 -1;23991 -1;24086 -1;29800 -1;29892 -1;30043 -1;30216 -1;33635 -1;33804 -1;34168 -1;34364 -1;29806 -1;29893 -1;30052 -1;30217 -1;33636 -1;33805 -1;34169 -1;34365 -1;36199 -1;36241 -1;36326 -1;36375 -1;36509 -1;36581 -1;36623 -1;36673 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08031 B09408.0;20093 B09408.1;20352 B09408.2;20513 B09408.3;20749 B09408.4;23761 B09408.5;23902 B09408.6;23991 B09408.64;24086 B09408.8;29800 B09408.9;29892 B09408.10;30043 B09408.75;30216 B09408.12;33635 B09408.13;33804 B09408.14;34168 B09408.15;34364 B09408.16;29806 B09408.17;29893 B09408.73;30052 B09408.74;30217 B09408.20;33636 B09408.21;33805 B09408.22;34169 B09408.23;34365 B09408.24;36199 B09408.25;36241 B09408.26;36326 B09408.27;36375 B09408.28;36509 B09408.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3631611) 67108864, degreeTerms% "08028 1;08030 -1;24842 -1;25047 -1;25399 -1;25571 -1;27916 -1;28062 -1;29321 -1;29634 -1;29800 -1;29892 -1;30043 -1;30216 -1;33635 -1;33804 -1;34168 -1;34364 -1;35033 -1;35126 -1;35331 -1;35443 -1;35808 -1;35853 -1;36077 -1;36130 -1;36199 -1;36241 -1;36326 -1;36375 -1;36509 -1;36581 -1;36623 -1;36673 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08030 B09408.0;24842 B09408.33;25047 B09408.78;25399 B09408.65;25571 B09408.36;27916 B09408.37;28062 B09408.61;29321 B09408.39;29634 B09408.40;29800 B09408.9;29892 B09408.10;30043 B09408.75;30216 B09408.12;33635 B09408.13;33804 B09408.14;34168 B09408.15;34364 B09408.16;35033 B09408.41;35126 B09408.42;35331 B09408.43;35443 B09408.44;35808 B09408.45;35853 B09408.46;36077 B09408.47;36130 B09408.48;36199 B09408.25;36241 B09408.26;36326 B09408.27;36375 B09408.28;36509 B09408.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3425999) 67108864, degreeTerms% "08028 1;08029 -1;24847 -1;25048 -1;25410 -1;25572 -1;27917 -1;28063 -1;29322 -1;29635 -1;29806 -1;29893 -1;30052 -1;30217 -1;33636 -1;33805 -1;34169 -1;34365 -1;35033 -1;35126 -1;35331 -1;35443 -1;35808 -1;35853 -1;36077 -1;36130 -1;36199 -1;36241 -1;36326 -1;36375 -1;36509 -1;36581 -1;36623 -1;36673 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08029 B09408.0;24847 B09408.49;25048 B09408.71;25410 B09408.66;25572 B09408.52;27917 B09408.53;28063 B09408.54;29322 B09408.55;29635 B09408.56;29806 B09408.17;29893 B09408.73;30052 B09408.74;30217 B09408.20;33636 B09408.21;33805 B09408.22;34169 B09408.23;34365 B09408.24;35033 B09408.41;35126 B09408.42;35331 B09408.43;35443 B09408.44;35808 B09408.45;35853 B09408.46;36077 B09408.47;36130 B09408.48;36199 B09408.25;36241 B09408.26;36326 B09408.27;36375 B09408.28;36509 B09408.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1872063) 67108864, degreeTerms% "08035 1;08040 -1;17231 -1;17618 -1;19994 -1;20644 -1;20353 -1;20750 -1;23903 -1;24088 -1;25049 -2;25573 -2;28063 -2;29637 -2;29896 -2;30220 -2;33809 -2;34369 -2;35128 -1;35445 -1;35856 -1;36133 -1;36244 -1;36378 -1;36582 -1;36674 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08040 B09408.0;17231 B09408.57;17618 B09408.58;19994 B09408.70;20644 B09408.60;20353 B09408.2;20750 B09408.4;23903 B09408.6;24088 B09408.8;25049 B09408.78;25573 B09408.36;28063 B09408.38;29637 B09408.40;29896 B09408.79;30220 B09408.12;33809 B09408.14;34369 B09408.16;25049 B09408.71;25573 B09408.52;28063 B09408.72;29637 B09408.56;29896 B09408.73;30220 B09408.20;33809 B09408.22;34369 B09408.24;35128 B09408.42;35445 B09408.44;35856 B09408.46;36133 B09408.48;36244 B09408.26;36378 B09408.28;36582 B09408.30;36674 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3143) 16777216, degreeTerms% "08035 1;08039 -1;17366 -1;17618 -1;20447 -1;20644 -1;20517 -1;20750 -1;23995 -1;24088 -1;25415 -2;25573 -2;29324 -2;29637 -2;30056 -2;30220 -2;34173 -2;34369 -2;35333 -1;35445 -1;36080 -1;36133 -1;36329 -1;36378 -1;36624 -1;36674 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08039 B09408.0;17366 B09408.62;17618 B09408.58;20447 B09408.63;20644 B09408.60;20517 B09408.3;20750 B09408.4;23995 B09408.64;24088 B09408.8;25415 B09408.65;25573 B09408.36;29324 B09408.39;29637 B09408.40;30056 B09408.75;30220 B09408.12;34173 B09408.15;34369 B09408.16;25415 B09408.66;25573 B09408.52;29324 B09408.55;29637 B09408.56;30056 B09408.74;30220 B09408.20;34173 B09408.23;34369 B09408.24;35333 B09408.43;35445 B09408.44;36080 B09408.47;36133 B09408.48;36329 B09408.27;36378 B09408.28;36624 B09408.31;36674 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-32629) 1048576, degreeTerms% "08035 1;08038 -1;19475 -1;19994 -1;20447 -1;20644 -1;23762 -1;23903 -1;23995 -1;24088 -1;27915 -2;28063 -2;29324 -2;29637 -2;33640 -2;33809 -2;34173 -2;34369 -2;35811 -1;35856 -1;36080 -1;36133 -1;36510 -1;36582 -1;36624 -1;36674 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08038 B09408.0;19475 B09408.67;19994 B09408.70;20447 B09408.63;20644 B09408.60;23762 B09408.5;23903 B09408.6;23995 B09408.64;24088 B09408.8;27915 B09408.37;28063 B09408.38;29324 B09408.39;29637 B09408.40;33640 B09408.13;33809 B09408.14;34173 B09408.15;34369 B09408.16;27915 B09408.53;28063 B09408.72;29324 B09408.55;29637 B09408.56;33640 B09408.21;33809 B09408.22;34173 B09408.23;34369 B09408.24;35811 B09408.45;35856 B09408.46;36080 B09408.47;36133 B09408.48;36510 B09408.29;36582 B09408.30;36624 B09408.31;36674 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-179207) 16777216, degreeTerms% "08035 1;08037 -1;20094 -1;20353 -1;20517 -1;20750 -1;23762 -1;23903 -1;23995 -1;24088 -1;29808 -2;29896 -2;30056 -2;30220 -2;33640 -2;33809 -2;34173 -2;34369 -2;36202 -1;36244 -1;36329 -1;36378 -1;36510 -1;36582 -1;36624 -1;36674 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08037 B09408.0;20094 B09408.1;20353 B09408.2;20517 B09408.3;20750 B09408.4;23762 B09408.5;23903 B09408.6;23995 B09408.64;24088 B09408.8;29808 B09408.9;29896 B09408.79;30056 B09408.75;30220 B09408.12;33640 B09408.13;33809 B09408.14;34173 B09408.15;34369 B09408.16;29808 B09408.17;29896 B09408.73;30056 B09408.74;30220 B09408.20;33640 B09408.21;33809 B09408.22;34173 B09408.23;34369 B09408.24;36202 B09408.25;36244 B09408.26;36329 B09408.27;36378 B09408.28;36510 B09408.29;36582 B09408.30;36624 B09408.31;36674 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-408645) 33554432, degreeTerms% "08035 1;08036 -1;24849 -1;25049 -1;25415 -1;25573 -1;27915 -1;28063 -1;29324 -1;29637 -1;29808 -1;29896 -1;30056 -1;30220 -1;33640 -1;33809 -1;34173 -1;34369 -1;35035 -1;35128 -1;35333 -1;35445 -1;35811 -1;35856 -1;36080 -1;36133 -1;36202 -1;36244 -1;36329 -1;36378 -1;36510 -1;36582 -1;36624 -1;36674 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08036 B09408.68;24849 B09408.33;25049 B09408.78;25415 B09408.65;25573 B09408.36;27915 B09408.37;28063 B09408.38;29324 B09408.39;29637 B09408.40;29808 B09408.9;29896 B09408.79;30056 B09408.75;30220 B09408.12;33640 B09408.13;33809 B09408.14;34173 B09408.15;34369 B09408.16;35035 B09408.41;35128 B09408.42;35333 B09408.43;35445 B09408.44;35811 B09408.45;35856 B09408.46;36080 B09408.47;36133 B09408.48;36202 B09408.25;36244 B09408.26;36329 B09408.27;36378 B09408.28;36510 B09408.29;36582 B09408.30;36624 B09408.31;36674 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-408645) 33554432, degreeTerms% "08035 1;08036 -1;24849 -1;25049 -1;25415 -1;25573 -1;27915 -1;28063 -1;29324 -1;29637 -1;29808 -1;29896 -1;30056 -1;30220 -1;33640 -1;33809 -1;34173 -1;34369 -1;35035 -1;35128 -1;35333 -1;35445 -1;35811 -1;35856 -1;36080 -1;36133 -1;36202 -1;36244 -1;36329 -1;36378 -1;36510 -1;36582 -1;36624 -1;36674 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-498773) 33554432, degreeTerms% "08041 1;08047 -1;17232 -1;17619 -1;19995 -1;20649 -1;20355 -1;20752 -1;23905 -1;24090 -1;25046 -1;25575 -1;28065 -1;29645 -1;29891 -1;30221 -1;33810 -1;34370 -1;25051 -1;25580 -1;28070 -1;29650 -1;29897 -1;30226 -1;33816 -1;34376 -1;35129 -1;35446 -1;35857 -1;36134 -1;36245 -1;36379 -1;36583 -1;36675 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08047 B09408.0;17232 B09408.57;17619 B09408.58;19995 B09408.59;20649 B09408.60;20355 B09408.2;20752 B09408.4;23905 B09408.6;24090 B09408.8;25046 B09408.34;25575 B09408.36;28065 B09408.61;29645 B09408.40;29891 B09408.10;30221 B09408.12;33810 B09408.14;34370 B09408.16;25051 B09408.71;25580 B09408.52;28070 B09408.54;29650 B09408.56;29897 B09408.18;30226 B09408.20;33816 B09408.22;34376 B09408.24;35129 B09408.42;35446 B09408.44;35857 B09408.46;36134 B09408.48;36245 B09408.26;36379 B09408.28;36583 B09408.30;36675 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-692347) 67108864, degreeTerms% "08041 1;08046 -1;17367 -1;17619 -1;20455 -1;20649 -1;20526 -1;20752 -1;24005 -1;24090 -1;25398 -1;25575 -1;29332 -1;29645 -1;30042 -1;30221 -1;34174 -1;34370 -1;25422 -1;25580 -1;29337 -1;29650 -1;30058 -1;30226 -1;34180 -1;34376 -1;35334 -1;35446 -1;36081 -1;36134 -1;36330 -1;36379 -1;36625 -1;36675 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08046 B09408.0;17367 B09408.62;17619 B09408.58;20455 B09408.63;20649 B09408.60;20526 B09408.3;20752 B09408.4;24005 B09408.64;24090 B09408.8;25398 B09408.65;25575 B09408.36;29332 B09408.39;29645 B09408.40;30042 B09408.75;30221 B09408.12;34174 B09408.15;34370 B09408.16;25422 B09408.66;25580 B09408.52;29337 B09408.55;29650 B09408.56;30058 B09408.74;30226 B09408.20;34180 B09408.23;34376 B09408.24;35334 B09408.43;35446 B09408.44;36081 B09408.47;36134 B09408.48;36330 B09408.27;36379 B09408.28;36625 B09408.31;36675 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-128511) 8388608, degreeTerms% "08041 1;08045 -1;19503 -1;19995 -1;20455 -1;20649 -1;23765 -1;23905 -1;24005 -1;24090 -1;27928 -1;28065 -1;29332 -1;29645 -1;33641 -1;33810 -1;34174 -1;34370 -1;27931 -1;28070 -1;29337 -1;29650 -1;33647 -1;33816 -1;34180 -1;34376 -1;35812 -1;35857 -1;36081 -1;36134 -1;36511 -1;36583 -1;36625 -1;36675 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08045 B09408.0;19503 B09408.67;19995 B09408.59;20455 B09408.63;20649 B09408.60;23765 B09408.5;23905 B09408.6;24005 B09408.64;24090 B09408.8;27928 B09408.37;28065 B09408.61;29332 B09408.39;29645 B09408.40;33641 B09408.13;33810 B09408.14;34174 B09408.15;34370 B09408.16;27931 B09408.53;28070 B09408.54;29337 B09408.55;29650 B09408.56;33647 B09408.21;33816 B09408.22;34180 B09408.23;34376 B09408.24;35812 B09408.45;35857 B09408.46;36081 B09408.47;36134 B09408.48;36511 B09408.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-657293) 33554432, degreeTerms% "08041 1;08044 -1;20096 -1;20355 -1;20526 -1;20752 -1;23765 -1;23905 -1;24005 -1;24090 -1;29799 -1;29891 -1;30042 -1;30221 -1;33641 -1;33810 -1;34174 -1;34370 -1;29810 -1;29897 -1;30058 -1;30226 -1;33647 -1;33816 -1;34180 -1;34376 -1;36203 -1;36245 -1;36330 -1;36379 -1;36511 -1;36583 -1;36625 -1;36675 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08044 B09408.0;20096 B09408.1;20355 B09408.2;20526 B09408.3;20752 B09408.4;23765 B09408.5;23905 B09408.6;24005 B09408.64;24090 B09408.8;29799 B09408.9;29891 B09408.10;30042 B09408.75;30221 B09408.12;33641 B09408.13;33810 B09408.14;34174 B09408.15;34370 B09408.16;29810 B09408.17;29897 B09408.18;30058 B09408.74;30226 B09408.20;33647 B09408.21;33816 B09408.22;34180 B09408.23;34376 B09408.24;36203 B09408.25;36245 B09408.26;36330 B09408.27;36379 B09408.28;36511 B09408.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1074921) 67108864, degreeTerms% "08041 1;08043 -1;24841 -1;25046 -1;25398 -1;25575 -1;27928 -1;28065 -1;29332 -1;29645 -1;29799 -1;29891 -1;30042 -1;30221 -1;33641 -1;33810 -1;34174 -1;34370 -1;35036 -1;35129 -1;35334 -1;35446 -1;35812 -1;35857 -1;36081 -1;36134 -1;36203 -1;36245 -1;36330 -1;36379 -1;36511 -1;36583 -1;36625 -1;36675 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08043 B09408.0;24841 B09408.33;25046 B09408.34;25398 B09408.65;25575 B09408.36;27928 B09408.37;28065 B09408.61;29332 B09408.39;29645 B09408.40;29799 B09408.9;29891 B09408.10;30042 B09408.75;30221 B09408.12;33641 B09408.13;33810 B09408.14;34174 B09408.15;34370 B09408.16;35036 B09408.41;35129 B09408.42;35334 B09408.43;35446 B09408.44;35812 B09408.45;35857 B09408.46;36081 B09408.47;36134 B09408.48;36203 B09408.25;36245 B09408.26;36330 B09408.27;36379 B09408.28;36511 B09408.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-889445) 67108864, degreeTerms% "08041 1;08042 -1;24850 -1;25051 -1;25422 -1;25580 -1;27931 -1;28070 -1;29337 -1;29650 -1;29810 -1;29897 -1;30058 -1;30226 -1;33647 -1;33816 -1;34180 -1;34376 -1;35036 -1;35129 -1;35334 -1;35446 -1;35812 -1;35857 -1;36081 -1;36134 -1;36203 -1;36245 -1;36330 -1;36379 -1;36511 -1;36583 -1;36625 -1;36675 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08042 B09408.0;24850 B09408.49;25051 B09408.71;25422 B09408.66;25580 B09408.52;27931 B09408.53;28070 B09408.54;29337 B09408.55;29650 B09408.56;29810 B09408.17;29897 B09408.18;30058 B09408.74;30226 B09408.20;33647 B09408.21;33816 B09408.22;34180 B09408.23;34376 B09408.24;35036 B09408.41;35129 B09408.42;35334 B09408.43;35446 B09408.44;35812 B09408.45;35857 B09408.46;36081 B09408.47;36134 B09408.48;36203 B09408.25;36245 B09408.26;36330 B09408.27;36379 B09408.28;36511 B09408.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1990613) 67108864, degreeTerms% "08048 1;08053 -1;17233 -1;17620 -1;19996 -1;20650 -1;20356 -1;20753 -1;23906 -1;24091 -1;25048 -2;25577 -2;28066 -2;29646 -2;29893 -2;30222 -2;33811 -2;34371 -2;35130 -1;35447 -1;35858 -1;36135 -1;36246 -1;36380 -1;36584 -1;36676 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08053 B09408.0;17233 B09408.57;17620 B09408.58;19996 B09408.59;20650 B09408.60;20356 B09408.2;20753 B09408.4;23906 B09408.6;24091 B09408.8;25048 B09408.34;25577 B09408.36;28066 B09408.61;29646 B09408.40;29893 B09408.10;30222 B09408.12;33811 B09408.14;34371 B09408.16;25048 B09408.50;25577 B09408.52;28066 B09408.54;29646 B09408.56;29893 B09408.18;30222 B09408.20;33811 B09408.22;34371 B09408.24;35130 B09408.42;35447 B09408.44;35858 B09408.46;36135 B09408.48;36246 B09408.26;36380 B09408.28;36584 B09408.30;36676 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1335307) 67108864, degreeTerms% "08048 1;08052 -1;17368 -1;17620 -1;20456 -1;20650 -1;20527 -1;20753 -1;24006 -1;24091 -1;25401 -2;25577 -2;29333 -2;29646 -2;30044 -2;30222 -2;34175 -2;34371 -2;35335 -1;35447 -1;36082 -1;36135 -1;36331 -1;36380 -1;36626 -1;36676 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08052 B09408.0;17368 B09408.62;17620 B09408.58;20456 B09408.63;20650 B09408.60;20527 B09408.3;20753 B09408.4;24006 B09408.64;24091 B09408.8;25401 B09408.65;25577 B09408.36;29333 B09408.39;29646 B09408.40;30044 B09408.75;30222 B09408.12;34175 B09408.15;34371 B09408.16;25401 B09408.66;25577 B09408.52;29333 B09408.55;29646 B09408.56;30044 B09408.74;30222 B09408.20;34175 B09408.23;34371 B09408.24;35335 B09408.43;35447 B09408.44;36082 B09408.47;36135 B09408.48;36331 B09408.27;36380 B09408.28;36626 B09408.31;36676 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-505213) 16777216, degreeTerms% "08048 1;08051 -1;19504 -1;19996 -1;20456 -1;20650 -1;23766 -1;23906 -1;24006 -1;24091 -1;27929 -2;28066 -2;29333 -2;29646 -2;33642 -2;33811 -2;34175 -2;34371 -2;35813 -1;35858 -1;36082 -1;36135 -1;36512 -1;36584 -1;36626 -1;36676 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08051 B09408.0;19504 B09408.67;19996 B09408.59;20456 B09408.63;20650 B09408.60;23766 B09408.5;23906 B09408.6;24006 B09408.64;24091 B09408.8;27929 B09408.37;28066 B09408.61;29333 B09408.39;29646 B09408.40;33642 B09408.13;33811 B09408.14;34175 B09408.15;34371 B09408.16;27929 B09408.53;28066 B09408.54;29333 B09408.55;29646 B09408.56;33642 B09408.21;33811 B09408.22;34175 B09408.23;34371 B09408.24;35813 B09408.45;35858 B09408.46;36082 B09408.47;36135 B09408.48;36512 B09408.29;36584 B09408.30;36626 B09408.31;36676 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-532723) 16777216, degreeTerms% "08048 1;08050 -1;20097 -1;20356 -1;20527 -1;20753 -1;23766 -1;23906 -1;24006 -1;24091 -1;29801 -2;29893 -2;30044 -2;30222 -2;33642 -2;33811 -2;34175 -2;34371 -2;36204 -1;36246 -1;36331 -1;36380 -1;36512 -1;36584 -1;36626 -1;36676 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08050 B09408.0;20097 B09408.1;20356 B09408.2;20527 B09408.3;20753 B09408.4;23766 B09408.5;23906 B09408.6;24006 B09408.64;24091 B09408.8;29801 B09408.9;29893 B09408.10;30044 B09408.75;30222 B09408.12;33642 B09408.13;33811 B09408.14;34175 B09408.15;34371 B09408.16;29801 B09408.17;29893 B09408.18;30044 B09408.74;30222 B09408.20;33642 B09408.21;33811 B09408.22;34175 B09408.23;34371 B09408.24;36204 B09408.25;36246 B09408.26;36331 B09408.27;36380 B09408.28;36512 B09408.29;36584 B09408.30;36626 B09408.31;36676 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1652009) 67108864, degreeTerms% "08048 1;08049 -1;24843 -1;25048 -1;25401 -1;25577 -1;27929 -1;28066 -1;29333 -1;29646 -1;29801 -1;29893 -1;30044 -1;30222 -1;33642 -1;33811 -1;34175 -1;34371 -1;35037 -1;35130 -1;35335 -1;35447 -1;35813 -1;35858 -1;36082 -1;36135 -1;36204 -1;36246 -1;36331 -1;36380 -1;36512 -1;36584 -1;36626 -1;36676 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08049 B09408.68;24843 B09408.33;25048 B09408.34;25401 B09408.65;25577 B09408.36;27929 B09408.37;28066 B09408.61;29333 B09408.39;29646 B09408.40;29801 B09408.9;29893 B09408.10;30044 B09408.75;30222 B09408.12;33642 B09408.13;33811 B09408.14;34175 B09408.15;34371 B09408.16;35037 B09408.41;35130 B09408.42;35335 B09408.43;35447 B09408.44;35813 B09408.45;35858 B09408.46;36082 B09408.47;36135 B09408.48;36204 B09408.25;36246 B09408.26;36331 B09408.27;36380 B09408.28;36512 B09408.29;36584 B09408.30;36626 B09408.31;36676 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1652009) 67108864, degreeTerms% "08048 1;08049 -1;24843 -1;25048 -1;25401 -1;25577 -1;27929 -1;28066 -1;29333 -1;29646 -1;29801 -1;29893 -1;30044 -1;30222 -1;33642 -1;33811 -1;34175 -1;34371 -1;35037 -1;35130 -1;35335 -1;35447 -1;35813 -1;35858 -1;36082 -1;36135 -1;36204 -1;36246 -1;36331 -1;36380 -1;36512 -1;36584 -1;36626 -1;36676 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1283415) 33554432, degreeTerms% "08054 1;08060 -1;17234 -1;17621 -1;19997 -1;20652 -1;20357 -1;20754 -1;23907 -1;24093 -1;25050 -1;25578 -1;28068 -1;29648 -1;29895 -1;30225 -1;33815 -1;34375 -1;25052 -1;25581 -1;28071 -1;29652 -1;29899 -1;30229 -1;33820 -1;34380 -1;35133 -1;35450 -1;35861 -1;36138 -1;36249 -1;36383 -1;36585 -1;36677 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08060 B09408.0;17234 B09408.57;17621 B09408.58;19997 B09408.59;20652 B09408.60;20357 B09408.2;20754 B09408.4;23907 B09408.6;24093 B09408.8;25050 B09408.34;25578 B09408.36;28068 B09408.61;29648 B09408.40;29895 B09408.10;30225 B09408.12;33815 B09408.14;34375 B09408.16;25052 B09408.71;25581 B09408.52;28071 B09408.54;29652 B09408.56;29899 B09408.18;30229 B09408.20;33820 B09408.22;34380 B09408.24;35133 B09408.42;35450 B09408.44;35861 B09408.46;36138 B09408.48;36249 B09408.26;36383 B09408.28;36585 B09408.30;36677 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2705641) 33554432, degreeTerms% "08054 1;08059 -1;17374 -1;17621 -1;20459 -1;20652 -1;20532 -1;20754 -1;24009 -1;24093 -1;25407 -1;25578 -1;29335 -1;29648 -1;30049 -1;30225 -1;34179 -1;34375 -1;25425 -1;25581 -1;29339 -1;29652 -1;30061 -1;30229 -1;34184 -1;34380 -1;35338 -1;35450 -1;36086 -1;36138 -1;36335 -1;36383 -1;36627 -1;36677 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08059 B09408.0;17374 B09408.62;17621 B09408.58;20459 B09408.63;20652 B09408.60;20532 B09408.3;20754 B09408.4;24009 B09408.64;24093 B09408.8;25407 B09408.65;25578 B09408.36;29335 B09408.39;29648 B09408.40;30049 B09408.75;30225 B09408.12;34179 B09408.15;34375 B09408.16;25425 B09408.66;25581 B09408.52;29339 B09408.55;29652 B09408.56;30061 B09408.74;30229 B09408.20;34184 B09408.23;34380 B09408.24;35338 B09408.43;35450 B09408.44;36086 B09408.47;36138 B09408.48;36335 B09408.27;36383 B09408.28;36627 B09408.31;36677 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-613923) 67108864, degreeTerms% "08054 1;08058 -1;19486 -1;19997 -1;20459 -1;20652 -1;23767 -1;23907 -1;24009 -1;24093 -1;27925 -1;28068 -1;29335 -1;29648 -1;33646 -1;33815 -1;34179 -1;34375 -1;27926 -1;28071 -1;29339 -1;29652 -1;33651 -1;33820 -1;34184 -1;34380 -1;35817 -1;35861 -1;36086 -1;36138 -1;36513 -1;36585 -1;36627 -1;36677 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08058 B09408.0;19486 B09408.67;19997 B09408.59;20459 B09408.63;20652 B09408.60;23767 B09408.5;23907 B09408.6;24009 B09408.64;24093 B09408.8;27925 B09408.37;28068 B09408.61;29335 B09408.39;29648 B09408.40;33646 B09408.13;33815 B09408.14;34179 B09408.15;34375 B09408.16;27926 B09408.53;28071 B09408.54;29339 B09408.55;29652 B09408.56;33651 B09408.21;33820 B09408.22;34184 B09408.23;34380 B09408.24;35817 B09408.45;35861 B09408.46;36086 B09408.47;36138 B09408.48;36513 B09408.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2233081) 67108864, degreeTerms% "08054 1;08057 -1;20098 -1;20357 -1;20532 -1;20754 -1;23767 -1;23907 -1;24009 -1;24093 -1;29803 -1;29895 -1;30049 -1;30225 -1;33646 -1;33815 -1;34179 -1;34375 -1;29812 -1;29899 -1;30061 -1;30229 -1;33651 -1;33820 -1;34184 -1;34380 -1;36208 -1;36249 -1;36335 -1;36383 -1;36513 -1;36585 -1;36627 -1;36677 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08057 B09408.0;20098 B09408.1;20357 B09408.2;20532 B09408.3;20754 B09408.4;23767 B09408.5;23907 B09408.6;24009 B09408.64;24093 B09408.8;29803 B09408.9;29895 B09408.10;30049 B09408.75;30225 B09408.12;33646 B09408.13;33815 B09408.14;34179 B09408.15;34375 B09408.16;29812 B09408.17;29899 B09408.18;30061 B09408.74;30229 B09408.20;33651 B09408.21;33820 B09408.22;34184 B09408.23;34380 B09408.24;36208 B09408.25;36249 B09408.26;36335 B09408.27;36383 B09408.28;36513 B09408.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1045175) 67108864, degreeTerms% "08054 1;08056 -1;24845 -1;25050 -1;25407 -1;25578 -1;27925 -1;28068 -1;29335 -1;29648 -1;29803 -1;29895 -1;30049 -1;30225 -1;33646 -1;33815 -1;34179 -1;34375 -1;35040 -1;35133 -1;35338 -1;35450 -1;35817 -1;35861 -1;36086 -1;36138 -1;36208 -1;36249 -1;36335 -1;36383 -1;36513 -1;36585 -1;36627 -1;36677 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08056 B09408.0;24845 B09408.33;25050 B09408.34;25407 B09408.65;25578 B09408.36;27925 B09408.37;28068 B09408.61;29335 B09408.39;29648 B09408.40;29803 B09408.9;29895 B09408.10;30049 B09408.75;30225 B09408.12;33646 B09408.13;33815 B09408.14;34179 B09408.15;34375 B09408.16;35040 B09408.41;35133 B09408.42;35338 B09408.43;35450 B09408.44;35817 B09408.45;35861 B09408.46;36086 B09408.47;36138 B09408.48;36208 B09408.25;36249 B09408.26;36335 B09408.27;36383 B09408.28;36513 B09408.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-889637) 67108864, degreeTerms% "08054 1;08055 -1;24852 -1;25052 -1;25425 -1;25581 -1;27926 -1;28071 -1;29339 -1;29652 -1;29812 -1;29899 -1;30061 -1;30229 -1;33651 -1;33820 -1;34184 -1;34380 -1;35040 -1;35133 -1;35338 -1;35450 -1;35817 -1;35861 -1;36086 -1;36138 -1;36208 -1;36249 -1;36335 -1;36383 -1;36513 -1;36585 -1;36627 -1;36677 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08055 B09408.0;24852 B09408.49;25052 B09408.71;25425 B09408.66;25581 B09408.52;27926 B09408.53;28071 B09408.54;29339 B09408.55;29652 B09408.56;29812 B09408.17;29899 B09408.18;30061 B09408.74;30229 B09408.20;33651 B09408.21;33820 B09408.22;34184 B09408.23;34380 B09408.24;35040 B09408.41;35133 B09408.42;35338 B09408.43;35450 B09408.44;35817 B09408.45;35861 B09408.46;36086 B09408.47;36138 B09408.48;36208 B09408.25;36249 B09408.26;36335 B09408.27;36383 B09408.28;36513 B09408.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1401357) 67108864, degreeTerms% "08061 1;08066 -1;17235 -1;17622 -1;19995 -1;20655 -1;20359 -1;20755 -1;23909 -1;24096 -1;25053 -2;25583 -2;28070 -2;29657 -2;29902 -2;30235 -2;33830 -2;34390 -2;35137 -1;35454 -1;35862 -1;36139 -1;36250 -1;36384 -1;36586 -1;36678 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08066 B09408.0;17235 B09408.57;17622 B09408.58;19995 B09408.70;20655 B09408.60;20359 B09408.2;20755 B09408.4;23909 B09408.6;24096 B09408.8;25053 B09408.78;25583 B09408.36;28070 B09408.38;29657 B09408.40;29902 B09408.10;30235 B09408.12;33830 B09408.14;34390 B09408.16;25053 B09408.71;25583 B09408.52;28070 B09408.72;29657 B09408.56;29902 B09408.18;30235 B09408.20;33830 B09408.22;34390 B09408.24;35137 B09408.42;35454 B09408.44;35862 B09408.46;36139 B09408.48;36250 B09408.26;36384 B09408.28;36586 B09408.30;36678 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1066219) 67108864, degreeTerms% "08061 1;08065 -1;17390 -1;17622 -1;20461 -1;20655 -1;20547 -1;20755 -1;24012 -1;24096 -1;25426 -2;25583 -2;29344 -2;29657 -2;30065 -2;30235 -2;34194 -2;34390 -2;35342 -1;35454 -1;36093 -1;36139 -1;36342 -1;36384 -1;36628 -1;36678 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08065 B09408.0;17390 B09408.62;17622 B09408.58;20461 B09408.63;20655 B09408.60;20547 B09408.3;20755 B09408.4;24012 B09408.64;24096 B09408.8;25426 B09408.35;25583 B09408.36;29344 B09408.39;29657 B09408.40;30065 B09408.75;30235 B09408.12;34194 B09408.15;34390 B09408.16;25426 B09408.51;25583 B09408.52;29344 B09408.55;29657 B09408.56;30065 B09408.74;30235 B09408.20;34194 B09408.23;34390 B09408.24;35342 B09408.43;35454 B09408.44;36093 B09408.47;36139 B09408.48;36342 B09408.27;36384 B09408.28;36628 B09408.31;36678 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1269345) 67108864, degreeTerms% "08061 1;08064 -1;19481 -1;19995 -1;20461 -1;20655 -1;23770 -1;23909 -1;24012 -1;24096 -1;27924 -2;28070 -2;29344 -2;29657 -2;33661 -2;33830 -2;34194 -2;34390 -2;35824 -1;35862 -1;36093 -1;36139 -1;36514 -1;36586 -1;36628 -1;36678 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08064 B09408.0;19481 B09408.67;19995 B09408.70;20461 B09408.63;20655 B09408.60;23770 B09408.5;23909 B09408.6;24012 B09408.64;24096 B09408.8;27924 B09408.37;28070 B09408.38;29344 B09408.39;29657 B09408.40;33661 B09408.13;33830 B09408.14;34194 B09408.15;34390 B09408.16;27924 B09408.53;28070 B09408.72;29344 B09408.55;29657 B09408.56;33661 B09408.21;33830 B09408.22;34194 B09408.23;34390 B09408.24;35824 B09408.45;35862 B09408.46;36093 B09408.47;36139 B09408.48;36514 B09408.29;36586 B09408.30;36628 B09408.31;36678 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2097821) 67108864, degreeTerms% "08061 1;08063 -1;20100 -1;20359 -1;20547 -1;20755 -1;23770 -1;23909 -1;24012 -1;24096 -1;29817 -2;29902 -2;30065 -2;30235 -2;33661 -2;33830 -2;34194 -2;34390 -2;36215 -1;36250 -1;36342 -1;36384 -1;36514 -1;36586 -1;36628 -1;36678 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08063 B09408.0;20100 B09408.1;20359 B09408.2;20547 B09408.3;20755 B09408.4;23770 B09408.5;23909 B09408.6;24012 B09408.64;24096 B09408.8;29817 B09408.9;29902 B09408.10;30065 B09408.75;30235 B09408.12;33661 B09408.13;33830 B09408.14;34194 B09408.15;34390 B09408.16;29817 B09408.17;29902 B09408.18;30065 B09408.74;30235 B09408.20;33661 B09408.21;33830 B09408.22;34194 B09408.23;34390 B09408.24;36215 B09408.25;36250 B09408.26;36342 B09408.27;36384 B09408.28;36514 B09408.29;36586 B09408.30;36628 B09408.31;36678 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-224647) 33554432, degreeTerms% "08061 1;08062 -1;24855 -1;25053 -1;25426 -1;25583 -1;27924 -1;28070 -1;29344 -1;29657 -1;29817 -1;29902 -1;30065 -1;30235 -1;33661 -1;33830 -1;34194 -1;34390 -1;35044 -1;35137 -1;35342 -1;35454 -1;35824 -1;35862 -1;36093 -1;36139 -1;36215 -1;36250 -1;36342 -1;36384 -1;36514 -1;36586 -1;36628 -1;36678 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08062 B09408.68;24855 B09408.33;25053 B09408.78;25426 B09408.35;25583 B09408.36;27924 B09408.37;28070 B09408.38;29344 B09408.39;29657 B09408.40;29817 B09408.9;29902 B09408.10;30065 B09408.75;30235 B09408.12;33661 B09408.13;33830 B09408.14;34194 B09408.15;34390 B09408.16;35044 B09408.41;35137 B09408.42;35342 B09408.43;35454 B09408.44;35824 B09408.45;35862 B09408.46;36093 B09408.47;36139 B09408.48;36215 B09408.25;36250 B09408.26;36342 B09408.27;36384 B09408.28;36514 B09408.29;36586 B09408.30;36628 B09408.31;36678 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-224647) 33554432, degreeTerms% "08061 1;08062 -1;24855 -1;25053 -1;25426 -1;25583 -1;27924 -1;28070 -1;29344 -1;29657 -1;29817 -1;29902 -1;30065 -1;30235 -1;33661 -1;33830 -1;34194 -1;34390 -1;35044 -1;35137 -1;35342 -1;35454 -1;35824 -1;35862 -1;36093 -1;36139 -1;36215 -1;36250 -1;36342 -1;36384 -1;36514 -1;36586 -1;36628 -1;36678 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (377543) 16777216, degreeTerms% "08067 1;08072 -1;17391 -1;17623 -1;20550 -1;20757 -1;20559 -1;20764 -1;24016 -1;24098 -1;25489 -2;25586 -2;30067 -2;30236 -2;30100 -2;30249 -2;34470 -2;34604 -2;35505 -1;35588 -1;36464 -1;36598 -1;36473 -1;36607 -1;36698 -1;36746 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08072 B09408.80;17391 B09408.81;17623 B09408.82;20550 B09408.83;20757 B09408.84;20559 B09408.85;20764 B09408.86;24016 B09408.87;24098 B09408.88;25489 B09408.89;25586 B09408.90;30067 B09408.91;30236 B09408.92;30100 B09408.93;30249 B09408.94;34470 B09408.95;34604 B09408.96;25489 B09408.97;25586 B09408.98;30067 B09408.99;30236 B09408.100;30100 B09408.101;30249 B09408.102;34470 B09408.103;34604 B09408.104;35505 B09408.105;35588 B09408.106;36464 B09408.107;36598 B09408.108;36473 B09408.109;36607 B09408.110;36698 B09408.111;36746 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2196179) 67108864, degreeTerms% "08067 1;08071 -1;17410 -1;17623 -1;20582 -1;20757 -1;20587 -1;20764 -1;24039 -1;24098 -1;25517 -2;25586 -2;30117 -2;30236 -2;30130 -2;30249 -2;34497 -2;34604 -2;35521 -1;35588 -1;36491 -1;36598 -1;36497 -1;36607 -1;36716 -1;36746 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08071 B09408.80;17410 B09408.113;17623 B09408.82;20582 B09408.114;20757 B09408.84;20587 B09408.115;20764 B09408.86;24039 B09408.116;24098 B09408.88;25517 B09408.117;25586 B09408.90;30117 B09408.118;30236 B09408.92;30130 B09408.119;30249 B09408.94;34497 B09408.120;34604 B09408.96;25517 B09408.121;25586 B09408.98;30117 B09408.122;30236 B09408.100;30130 B09408.123;30249 B09408.102;34497 B09408.124;34604 B09408.104;35521 B09408.125;35588 B09408.106;36491 B09408.126;36598 B09408.108;36497 B09408.127;36607 B09408.110;36716 B09408.128;36746 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (612951) 67108864, degreeTerms% "08067 1;08070 -1;20362 -1;20550 -1;20582 -1;20757 -1;23913 -1;24016 -1;24039 -1;24098 -1;29904 -2;30067 -2;30117 -2;30236 -2;34391 -2;34470 -2;34497 -2;34604 -2;36385 -1;36464 -1;36491 -1;36598 -1;36679 -1;36698 -1;36716 -1;36746 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08070 B09408.80;20362 B09408.129;20550 B09408.83;20582 B09408.114;20757 B09408.84;23913 B09408.130;24016 B09408.87;24039 B09408.116;24098 B09408.88;29904 B09408.131;30067 B09408.91;30117 B09408.118;30236 B09408.92;34391 B09408.132;34470 B09408.95;34497 B09408.120;34604 B09408.96;29904 B09408.133;30067 B09408.99;30117 B09408.122;30236 B09408.100;34391 B09408.134;34470 B09408.103;34497 B09408.124;34604 B09408.104;36385 B09408.135;36464 B09408.107;36491 B09408.126;36598 B09408.108;36679 B09408.136;36698 B09408.111;36716 B09408.128;36746 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-189171) 33554432, degreeTerms% "08067 1;08069 -1;20370 -1;20559 -1;20587 -1;20764 -1;23913 -1;24016 -1;24039 -1;24098 -1;29924 -2;30100 -2;30130 -2;30249 -2;34391 -2;34470 -2;34497 -2;34604 -2;36394 -1;36473 -1;36497 -1;36607 -1;36679 -1;36698 -1;36716 -1;36746 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08069 B09408.80;20370 B09408.137;20559 B09408.85;20587 B09408.115;20764 B09408.86;23913 B09408.130;24016 B09408.87;24039 B09408.116;24098 B09408.88;29924 B09408.138;30100 B09408.93;30130 B09408.119;30249 B09408.94;34391 B09408.132;34470 B09408.95;34497 B09408.120;34604 B09408.96;29924 B09408.139;30100 B09408.101;30130 B09408.123;30249 B09408.102;34391 B09408.134;34470 B09408.103;34497 B09408.124;34604 B09408.104;36394 B09408.140;36473 B09408.109;36497 B09408.127;36607 B09408.110;36679 B09408.136;36698 B09408.111;36716 B09408.128;36746 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (735337) 67108864, degreeTerms% "08067 1;08068 -1;25318 -1;25489 -1;25517 -1;25586 -1;29904 -1;30067 -1;30117 -1;30236 -1;29924 -1;30100 -1;30130 -1;30249 -1;34391 -1;34470 -1;34497 -1;34604 -1;35455 -1;35505 -1;35521 -1;35588 -1;36385 -1;36464 -1;36491 -1;36598 -1;36394 -1;36473 -1;36497 -1;36607 -1;36679 -1;36698 -1;36716 -1;36746 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08068 B09408.141;25318 B09408.142;25489 B09408.89;25517 B09408.117;25586 B09408.90;29904 B09408.131;30067 B09408.91;30117 B09408.118;30236 B09408.92;29924 B09408.138;30100 B09408.93;30130 B09408.119;30249 B09408.94;34391 B09408.132;34470 B09408.95;34497 B09408.120;34604 B09408.96;35455 B09408.143;35505 B09408.105;35521 B09408.125;35588 B09408.106;36385 B09408.135;36464 B09408.107;36491 B09408.126;36598 B09408.108;36394 B09408.140;36473 B09408.109;36497 B09408.127;36607 B09408.110;36679 B09408.136;36698 B09408.111;36716 B09408.128;36746 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (735337) 67108864, degreeTerms% "08067 1;08068 -1;25318 -1;25489 -1;25517 -1;25586 -1;29904 -1;30067 -1;30117 -1;30236 -1;29924 -1;30100 -1;30130 -1;30249 -1;34391 -1;34470 -1;34497 -1;34604 -1;35455 -1;35505 -1;35521 -1;35588 -1;36385 -1;36464 -1;36491 -1;36598 -1;36394 -1;36473 -1;36497 -1;36607 -1;36679 -1;36698 -1;36716 -1;36746 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (70081) 4194304, degreeTerms% "08073 1;08077 -1;17392 -1;17624 -1;20551 -2;20758 -2;24017 -1;24099 -1;25490 -2;25588 -2;30070 -4;30239 -4;34471 -2;34605 -2;35506 -1;35589 -1;36465 -2;36599 -2;36699 -1;36747 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08077 B09408.80;17392 B09408.81;17624 B09408.82;20551 B09408.83;20758 B09408.84;20551 B09408.85;20758 B09408.86;24017 B09408.87;24099 B09408.88;25490 B09408.89;25588 B09408.90;30070 B09408.91;30239 B09408.92;30070 B09408.93;30239 B09408.144;34471 B09408.95;34605 B09408.96;25490 B09408.97;25588 B09408.98;30070 B09408.99;30239 B09408.100;30070 B09408.101;30239 B09408.145;34471 B09408.103;34605 B09408.104;35506 B09408.105;35589 B09408.106;36465 B09408.107;36599 B09408.108;36465 B09408.109;36599 B09408.110;36699 B09408.111;36747 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4468583) 67108864, degreeTerms% "08073 1;08076 -1;17411 -1;17624 -1;20583 -2;20758 -2;24040 -1;24099 -1;25518 -2;25588 -2;30119 -4;30239 -4;34498 -2;34605 -2;35522 -1;35589 -1;36492 -2;36599 -2;36717 -1;36747 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08076 B09408.80;17411 B09408.113;17624 B09408.82;20583 B09408.114;20758 B09408.84;20583 B09408.115;20758 B09408.86;24040 B09408.116;24099 B09408.88;25518 B09408.117;25588 B09408.90;30119 B09408.118;30239 B09408.92;30119 B09408.119;30239 B09408.144;34498 B09408.120;34605 B09408.96;25518 B09408.121;25588 B09408.98;30119 B09408.122;30239 B09408.100;30119 B09408.123;30239 B09408.145;34498 B09408.124;34605 B09408.104;35522 B09408.125;35589 B09408.106;36492 B09408.126;36599 B09408.108;36492 B09408.127;36599 B09408.110;36717 B09408.128;36747 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-838295) 67108864, degreeTerms% "08073 1;08075 -1;20363 -1;20551 -1;20583 -1;20758 -1;23914 -1;24017 -1;24040 -1;24099 -1;29906 -2;30070 -2;30119 -2;30239 -2;34392 -2;34471 -2;34498 -2;34605 -2;36386 -1;36465 -1;36492 -1;36599 -1;36680 -1;36699 -1;36717 -1;36747 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08075 B09408.146;20363 B09408.129;20551 B09408.83;20583 B09408.114;20758 B09408.84;23914 B09408.130;24017 B09408.87;24040 B09408.116;24099 B09408.88;29906 B09408.131;30070 B09408.91;30119 B09408.118;30239 B09408.92;34392 B09408.132;34471 B09408.95;34498 B09408.120;34605 B09408.96;29906 B09408.133;30070 B09408.99;30119 B09408.122;30239 B09408.100;34392 B09408.134;34471 B09408.103;34498 B09408.124;34605 B09408.104;36386 B09408.135;36465 B09408.107;36492 B09408.126;36599 B09408.108;36680 B09408.136;36699 B09408.111;36717 B09408.128;36747 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-838295) 67108864, degreeTerms% "08073 1;08075 -1;20363 -1;20551 -1;20583 -1;20758 -1;23914 -1;24017 -1;24040 -1;24099 -1;29906 -2;30070 -2;30119 -2;30239 -2;34392 -2;34471 -2;34498 -2;34605 -2;36386 -1;36465 -1;36492 -1;36599 -1;36680 -1;36699 -1;36717 -1;36747 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-370803) 67108864, degreeTerms% "08073 1;08074 -1;25319 -1;25490 -1;25518 -1;25588 -1;29906 -2;30070 -2;30119 -2;30239 -2;34392 -1;34471 -1;34498 -1;34605 -1;35456 -1;35506 -1;35522 -1;35589 -1;36386 -2;36465 -2;36492 -2;36599 -2;36680 -1;36699 -1;36717 -1;36747 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08074 B09408.141;25319 B09408.142;25490 B09408.89;25518 B09408.117;25588 B09408.90;29906 B09408.131;30070 B09408.91;30119 B09408.118;30239 B09408.92;29906 B09408.138;30070 B09408.93;30119 B09408.119;30239 B09408.144;34392 B09408.132;34471 B09408.95;34498 B09408.120;34605 B09408.96;35456 B09408.143;35506 B09408.105;35522 B09408.125;35589 B09408.106;36386 B09408.135;36465 B09408.107;36492 B09408.126;36599 B09408.108;36386 B09408.140;36465 B09408.109;36492 B09408.127;36599 B09408.110;36680 B09408.136;36699 B09408.111;36717 B09408.128;36747 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-370803) 67108864, degreeTerms% "08073 1;08074 -1;25319 -1;25490 -1;25518 -1;25588 -1;29906 -2;30070 -2;30119 -2;30239 -2;34392 -1;34471 -1;34498 -1;34605 -1;35456 -1;35506 -1;35522 -1;35589 -1;36386 -2;36465 -2;36492 -2;36599 -2;36680 -1;36699 -1;36717 -1;36747 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (911429) 33554432, degreeTerms% "08078 1;08084 -1;17393 -1;17625 -1;20553 -1;20759 -1;20561 -1;20766 -1;24019 -1;24100 -1;25481 -1;25587 -1;30069 -1;30238 -1;30091 -1;30250 -1;34472 -1;34606 -1;25492 -1;25589 -1;30071 -1;30240 -1;30101 -1;30251 -1;34473 -1;34607 -1;35507 -1;35590 -1;36466 -1;36600 -1;36474 -1;36608 -1;36700 -1;36748 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08084 B09408.80;17393 B09408.81;17625 B09408.82;20553 B09408.83;20759 B09408.84;20561 B09408.85;20766 B09408.86;24019 B09408.87;24100 B09408.88;25481 B09408.89;25587 B09408.147;30069 B09408.91;30238 B09408.92;30091 B09408.93;30250 B09408.144;34472 B09408.95;34606 B09408.96;25492 B09408.97;25589 B09408.98;30071 B09408.99;30240 B09408.100;30101 B09408.101;30251 B09408.102;34473 B09408.103;34607 B09408.104;35507 B09408.105;35590 B09408.106;36466 B09408.107;36600 B09408.108;36474 B09408.109;36608 B09408.110;36700 B09408.111;36748 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-383127) 8388608, degreeTerms% "08078 1;08083 -1;17412 -1;17625 -1;20584 -1;20759 -1;20588 -1;20766 -1;24041 -1;24100 -1;25513 -1;25587 -1;30118 -1;30238 -1;30125 -1;30250 -1;34499 -1;34606 -1;25519 -1;25589 -1;30120 -1;30240 -1;30131 -1;30251 -1;34500 -1;34607 -1;35523 -1;35590 -1;36493 -1;36600 -1;36498 -1;36608 -1;36718 -1;36748 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08083 B09408.80;17412 B09408.113;17625 B09408.82;20584 B09408.114;20759 B09408.84;20588 B09408.115;20766 B09408.86;24041 B09408.116;24100 B09408.88;25513 B09408.117;25587 B09408.147;30118 B09408.118;30238 B09408.92;30125 B09408.119;30250 B09408.144;34499 B09408.120;34606 B09408.96;25519 B09408.121;25589 B09408.98;30120 B09408.122;30240 B09408.100;30131 B09408.123;30251 B09408.102;34500 B09408.124;34607 B09408.104;35523 B09408.125;35590 B09408.106;36493 B09408.126;36600 B09408.108;36498 B09408.127;36608 B09408.110;36718 B09408.128;36748 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-690267) 33554432, degreeTerms% "08078 1;08082 -1;20364 -1;20553 -1;20584 -1;20759 -1;23915 -1;24019 -1;24041 -1;24100 -1;29905 -1;30069 -1;30118 -1;30238 -1;34393 -1;34472 -1;34499 -1;34606 -1;29907 -1;30071 -1;30120 -1;30240 -1;34394 -1;34473 -1;34500 -1;34607 -1;36387 -1;36466 -1;36493 -1;36600 -1;36681 -1;36700 -1;36718 -1;36748 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08082 B09408.80;20364 B09408.129;20553 B09408.83;20584 B09408.114;20759 B09408.84;23915 B09408.130;24019 B09408.87;24041 B09408.116;24100 B09408.88;29905 B09408.131;30069 B09408.91;30118 B09408.118;30238 B09408.92;34393 B09408.132;34472 B09408.95;34499 B09408.120;34606 B09408.96;29907 B09408.133;30071 B09408.99;30120 B09408.122;30240 B09408.100;34394 B09408.134;34473 B09408.103;34500 B09408.124;34607 B09408.104;36387 B09408.135;36466 B09408.107;36493 B09408.126;36600 B09408.108;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-126829) 4194304, degreeTerms% "08078 1;08081 -1;20371 -1;20561 -1;20588 -1;20766 -1;23915 -1;24019 -1;24041 -1;24100 -1;29916 -1;30091 -1;30125 -1;30250 -1;34393 -1;34472 -1;34499 -1;34606 -1;29925 -1;30101 -1;30131 -1;30251 -1;34394 -1;34473 -1;34500 -1;34607 -1;36395 -1;36474 -1;36498 -1;36608 -1;36681 -1;36700 -1;36718 -1;36748 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08081 B09408.80;20371 B09408.137;20561 B09408.85;20588 B09408.115;20766 B09408.86;23915 B09408.130;24019 B09408.87;24041 B09408.116;24100 B09408.88;29916 B09408.138;30091 B09408.93;30125 B09408.119;30250 B09408.144;34393 B09408.132;34472 B09408.95;34499 B09408.120;34606 B09408.96;29925 B09408.139;30101 B09408.101;30131 B09408.123;30251 B09408.102;34394 B09408.134;34473 B09408.103;34500 B09408.124;34607 B09408.104;36395 B09408.140;36474 B09408.109;36498 B09408.127;36608 B09408.110;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-386227) 33554432, degreeTerms% "08078 1;08080 -1;25311 -1;25481 -1;25513 -1;25587 -1;29905 -1;30069 -1;30118 -1;30238 -1;29916 -1;30091 -1;30125 -1;30250 -1;34393 -1;34472 -1;34499 -1;34606 -1;35457 -1;35507 -1;35523 -1;35590 -1;36387 -1;36466 -1;36493 -1;36600 -1;36395 -1;36474 -1;36498 -1;36608 -1;36681 -1;36700 -1;36718 -1;36748 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08080 B09408.80;25311 B09408.142;25481 B09408.89;25513 B09408.117;25587 B09408.147;29905 B09408.131;30069 B09408.91;30118 B09408.118;30238 B09408.92;29916 B09408.138;30091 B09408.93;30125 B09408.119;30250 B09408.144;34393 B09408.132;34472 B09408.95;34499 B09408.120;34606 B09408.96;35457 B09408.143;35507 B09408.105;35523 B09408.125;35590 B09408.106;36387 B09408.135;36466 B09408.107;36493 B09408.126;36600 B09408.108;36395 B09408.140;36474 B09408.109;36498 B09408.127;36608 B09408.110;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-399209) 8388608, degreeTerms% "08078 1;08079 -1;25320 -1;25492 -1;25519 -1;25589 -1;29907 -1;30071 -1;30120 -1;30240 -1;29925 -1;30101 -1;30131 -1;30251 -1;34394 -1;34473 -1;34500 -1;34607 -1;35457 -1;35507 -1;35523 -1;35590 -1;36387 -1;36466 -1;36493 -1;36600 -1;36395 -1;36474 -1;36498 -1;36608 -1;36681 -1;36700 -1;36718 -1;36748 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08079 B09408.80;25320 B09408.148;25492 B09408.97;25519 B09408.121;25589 B09408.98;29907 B09408.133;30071 B09408.99;30120 B09408.122;30240 B09408.100;29925 B09408.139;30101 B09408.101;30131 B09408.123;30251 B09408.102;34394 B09408.134;34473 B09408.103;34500 B09408.124;34607 B09408.104;35457 B09408.143;35507 B09408.105;35523 B09408.125;35590 B09408.106;36387 B09408.135;36466 B09408.107;36493 B09408.126;36600 B09408.108;36395 B09408.140;36474 B09408.109;36498 B09408.127;36608 B09408.110;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-245443) 67108864, degreeTerms% "08085 1;08089 -1;17395 -1;17626 -1;20554 -1;20760 -1;20563 -1;20767 -1;24020 -1;24101 -1;25494 -2;25590 -2;30072 -2;30241 -2;30104 -2;30252 -2;34474 -2;34608 -2;35508 -1;35591 -1;36467 -1;36601 -1;36476 -1;36609 -1;36704 -1;36749 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08089 B09408.149;17395 B09408.81;17626 B09408.82;20554 B09408.83;20760 B09408.84;20563 B09408.85;20767 B09408.86;24020 B09408.87;24101 B09408.88;25494 B09408.89;25590 B09408.90;30072 B09408.91;30241 B09408.92;30104 B09408.93;30252 B09408.94;34474 B09408.95;34608 B09408.96;25494 B09408.97;25590 B09408.98;30072 B09408.99;30241 B09408.100;30104 B09408.101;30252 B09408.102;34474 B09408.103;34608 B09408.104;35508 B09408.105;35591 B09408.106;36467 B09408.107;36601 B09408.108;36476 B09408.109;36609 B09408.110;36704 B09408.111;36749 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-245443) 67108864, degreeTerms% "08085 1;08089 -1;17395 -1;17626 -1;20554 -1;20760 -1;20563 -1;20767 -1;24020 -1;24101 -1;25494 -2;25590 -2;30072 -2;30241 -2;30104 -2;30252 -2;34474 -2;34608 -2;35508 -1;35591 -1;36467 -1;36601 -1;36476 -1;36609 -1;36704 -1;36749 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-989825) 67108864, degreeTerms% "08085 1;08088 -1;20365 -1;20554 -2;20760 -1;23916 -1;24020 -2;24101 -1;29908 -2;30072 -4;30241 -2;34395 -2;34474 -4;34608 -2;36388 -1;36467 -2;36601 -1;36682 -1;36704 -2;36749 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08088 B09408.80;20365 B09408.129;20554 B09408.83;20554 B09408.114;20760 B09408.84;23916 B09408.130;24020 B09408.87;24020 B09408.116;24101 B09408.88;29908 B09408.131;30072 B09408.91;30072 B09408.118;30241 B09408.92;34395 B09408.132;34474 B09408.95;34474 B09408.120;34608 B09408.96;29908 B09408.133;30072 B09408.99;30072 B09408.122;30241 B09408.100;34395 B09408.134;34474 B09408.103;34474 B09408.124;34608 B09408.104;36388 B09408.135;36467 B09408.107;36467 B09408.126;36601 B09408.108;36682 B09408.136;36704 B09408.111;36704 B09408.128;36749 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (57959) 8388608, degreeTerms% "08085 1;08087 -1;20372 -1;20563 -2;20767 -1;23916 -1;24020 -2;24101 -1;29926 -2;30104 -4;30252 -2;34395 -2;34474 -4;34608 -2;36396 -1;36476 -2;36609 -1;36682 -1;36704 -2;36749 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08087 B09408.80;20372 B09408.137;20563 B09408.85;20563 B09408.115;20767 B09408.86;23916 B09408.130;24020 B09408.87;24020 B09408.116;24101 B09408.88;29926 B09408.138;30104 B09408.93;30104 B09408.119;30252 B09408.94;34395 B09408.132;34474 B09408.95;34474 B09408.120;34608 B09408.96;29926 B09408.139;30104 B09408.101;30104 B09408.123;30252 B09408.102;34395 B09408.134;34474 B09408.103;34474 B09408.124;34608 B09408.104;36396 B09408.140;36476 B09408.109;36476 B09408.127;36609 B09408.110;36682 B09408.136;36704 B09408.111;36704 B09408.128;36749 B09408.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-122029) 8388608, degreeTerms% "08085 1;08086 -1;25321 -1;25494 -2;25590 -1;29908 -1;30072 -2;30241 -1;29926 -1;30104 -2;30252 -1;34395 -1;34474 -2;34608 -1;35458 -1;35508 -2;35591 -1;36388 -1;36467 -2;36601 -1;36396 -1;36476 -2;36609 -1;36682 -1;36704 -2;36749 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08086 B09408.141;25321 B09408.142;25494 B09408.89;25494 B09408.117;25590 B09408.90;29908 B09408.131;30072 B09408.91;30072 B09408.118;30241 B09408.92;29926 B09408.138;30104 B09408.93;30104 B09408.119;30252 B09408.94;34395 B09408.132;34474 B09408.95;34474 B09408.120;34608 B09408.96;35458 B09408.143;35508 B09408.105;35508 B09408.125;35591 B09408.106;36388 B09408.135;36467 B09408.107;36467 B09408.126;36601 B09408.108;36396 B09408.140;36476 B09408.109;36476 B09408.127;36609 B09408.110;36682 B09408.136;36704 B09408.111;36704 B09408.128;36749 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-122029) 8388608, degreeTerms% "08085 1;08086 -1;25321 -1;25494 -2;25590 -1;29908 -1;30072 -2;30241 -1;29926 -1;30104 -2;30252 -1;34395 -1;34474 -2;34608 -1;35458 -1;35508 -2;35591 -1;36388 -1;36467 -2;36601 -1;36396 -1;36476 -2;36609 -1;36682 -1;36704 -2;36749 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1368073) 67108864, degreeTerms% "08090 1;08093 -1;17396 -1;17627 -1;20555 -1;20761 -2;20562 -1;24021 -1;24102 -1;25495 -2;25592 -2;30074 -2;30244 -4;30102 -2;34475 -2;34609 -2;35509 -1;35592 -1;36468 -1;36602 -2;36475 -1;36705 -1;36750 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08093 B09408.150;17396 B09408.81;17627 B09408.82;20555 B09408.83;20761 B09408.84;20562 B09408.85;20761 B09408.151;24021 B09408.87;24102 B09408.88;25495 B09408.89;25592 B09408.90;30074 B09408.91;30244 B09408.92;30102 B09408.93;30244 B09408.152;34475 B09408.95;34609 B09408.96;25495 B09408.97;25592 B09408.98;30074 B09408.99;30244 B09408.100;30102 B09408.101;30244 B09408.153;34475 B09408.103;34609 B09408.104;35509 B09408.105;35592 B09408.106;36468 B09408.107;36602 B09408.108;36475 B09408.109;36602 B09408.154;36705 B09408.111;36750 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1368073) 67108864, degreeTerms% "08090 1;08093 -1;17396 -1;17627 -1;20562 -1;20761 -2;20555 -1;24021 -1;24102 -1;25495 -2;25592 -2;30102 -2;30244 -4;30074 -2;34475 -2;34609 -2;35509 -1;35592 -1;36475 -1;36602 -2;36468 -1;36705 -1;36750 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08093 B09408.150;17396 B09408.81;17627 B09408.82;20555 B09408.83;20761 B09408.84;20562 B09408.85;20761 B09408.151;24021 B09408.87;24102 B09408.88;25495 B09408.89;25592 B09408.90;30074 B09408.91;30244 B09408.92;30102 B09408.93;30244 B09408.152;34475 B09408.95;34609 B09408.96;25495 B09408.97;25592 B09408.98;30074 B09408.99;30244 B09408.100;30102 B09408.101;30244 B09408.153;34475 B09408.103;34609 B09408.104;35509 B09408.105;35592 B09408.106;36468 B09408.107;36602 B09408.108;36475 B09408.109;36602 B09408.154;36705 B09408.111;36750 B09408.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-38173) 16777216, degreeTerms% "08090 1;08092 -1;20366 -1;20555 -1;20562 -1;20761 -1;23917 -1;24021 -2;24102 -1;29910 -2;30074 -2;30102 -2;30244 -2;34396 -2;34475 -4;34609 -2;36389 -1;36468 -1;36475 -1;36602 -1;36683 -1;36705 -2;36750 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08092 B09408.150;20366 B09408.129;20555 B09408.83;20562 B09408.114;20761 B09408.84;23917 B09408.130;24021 B09408.87;24021 B09408.155;24102 B09408.88;29910 B09408.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;29910 B09408.133;30074 B09408.99;30102 B09408.122;30244 B09408.100;34396 B09408.134;34475 B09408.103;34475 B09408.157;34609 B09408.104;36389 B09408.135;36468 B09408.107;36475 B09408.126;36602 B09408.108;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-38173) 16777216, degreeTerms% "08090 1;08092 -1;20366 -1;20562 -1;20555 -1;20761 -1;23917 -1;24021 -2;24102 -1;29910 -2;30102 -2;30074 -2;30244 -2;34396 -2;34475 -4;34609 -2;36389 -1;36475 -1;36468 -1;36602 -1;36683 -1;36705 -2;36750 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08092 B09408.150;20366 B09408.129;20555 B09408.83;20562 B09408.114;20761 B09408.84;23917 B09408.130;24021 B09408.87;24021 B09408.155;24102 B09408.88;29910 B09408.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;29910 B09408.133;30074 B09408.99;30102 B09408.122;30244 B09408.100;34396 B09408.134;34475 B09408.103;34475 B09408.157;34609 B09408.104;36389 B09408.135;36468 B09408.107;36475 B09408.126;36602 B09408.108;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-923179) 33554432, degreeTerms% "08090 1;08091 -1;25322 -1;25495 -2;25592 -1;29910 -2;30074 -2;30102 -2;30244 -2;34396 -1;34475 -2;34609 -1;35459 -1;35509 -2;35592 -1;36389 -2;36468 -2;36475 -2;36602 -2;36683 -1;36705 -2;36750 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08091 B09408.141;25322 B09408.142;25495 B09408.89;25495 B09408.159;25592 B09408.90;29910 B09408.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;29910 B09408.160;30102 B09408.93;30074 B09408.119;30244 B09408.152;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;35459 B09408.143;35509 B09408.105;35509 B09408.161;35592 B09408.106;36389 B09408.135;36468 B09408.107;36475 B09408.126;36602 B09408.108;36389 B09408.162;36475 B09408.109;36468 B09408.127;36602 B09408.154;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09520
end
end

/- ENReplay.Batches.Degree.B0149 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-923179) 33554432, degreeTerms% "08090 1;08091 -1;25322 -1;25495 -2;25592 -1;29910 -2;30074 -2;30102 -2;30244 -2;34396 -1;34475 -2;34609 -1;35459 -1;35509 -2;35592 -1;36389 -2;36468 -2;36475 -2;36602 -2;36683 -1;36705 -2;36750 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08091 B09408.141;25322 B09408.142;25495 B09408.89;25495 B09408.159;25592 B09408.90;29910 B09408.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;29910 B09408.160;30102 B09408.93;30074 B09408.119;30244 B09408.152;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;35459 B09408.143;35509 B09408.105;35509 B09408.161;35592 B09408.106;36389 B09408.135;36468 B09408.107;36475 B09408.126;36602 B09408.108;36389 B09408.162;36475 B09408.109;36468 B09408.127;36602 B09408.154;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1092847) 67108864, degreeTerms% "08094 1;08100 -1;17397 -1;17628 -1;20556 -1;20762 -1;20564 -1;20769 -1;24022 -1;24103 -1;25493 -1;25591 -1;30073 -1;30243 -1;30103 -1;30253 -1;34476 -1;34610 -1;25496 -1;25593 -1;30075 -1;30245 -1;30105 -1;30254 -1;34477 -1;34611 -1;35510 -1;35593 -1;36469 -1;36603 -1;36477 -1;36610 -1;36706 -1;36751 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08100 B09408.80;17397 B09408.81;17628 B09408.82;20556 B09408.83;20762 B09408.84;20564 B09408.85;20769 B09408.86;24022 B09408.87;24103 B09408.88;25493 B09408.89;25591 B09408.90;30073 B09408.91;30243 B09408.92;30103 B09408.93;30253 B09408.94;34476 B09408.95;34610 B09408.96;25496 B09408.97;25593 B09408.98;30075 B09408.99;30245 B09408.100;30105 B09408.101;30254 B09408.102;34477 B09408.103;34611 B09408.104;35510 B09408.105;35593 B09408.106;36469 B09408.107;36603 B09408.108;36477 B09408.109;36610 B09408.110;36706 B09408.111;36751 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1843497) 67108864, degreeTerms% "08094 1;08099 -1;17402 -1;17628 -1;20576 -1;20762 -1;20577 -1;20769 -1;24034 -1;24103 -1;25485 -1;25591 -1;30093 -1;30243 -1;30095 -1;30253 -1;34484 -1;34610 -1;25508 -1;25593 -1;30110 -1;30245 -1;30112 -1;30254 -1;34491 -1;34611 -1;35515 -1;35593 -1;36483 -1;36603 -1;36484 -1;36610 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08099 B09408.80;17402 B09408.113;17628 B09408.82;20576 B09408.114;20762 B09408.84;20577 B09408.115;20769 B09408.86;24034 B09408.116;24103 B09408.88;25485 B09408.117;25591 B09408.90;30093 B09408.118;30243 B09408.92;30095 B09408.119;30253 B09408.94;34484 B09408.120;34610 B09408.96;25508 B09408.121;25593 B09408.98;30110 B09408.122;30245 B09408.100;30112 B09408.123;30254 B09408.102;34491 B09408.124;34611 B09408.104;35515 B09408.125;35593 B09408.106;36483 B09408.126;36603 B09408.108;36484 B09408.127;36610 B09408.110;36712 B09408.128;36751 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (228039) 16777216, degreeTerms% "08094 1;08098 -1;20367 -1;20556 -1;20576 -1;20762 -1;23918 -1;24022 -1;24034 -1;24103 -1;29909 -1;30073 -1;30093 -1;30243 -1;34397 -1;34476 -1;34484 -1;34610 -1;29911 -1;30075 -1;30110 -1;30245 -1;34398 -1;34477 -1;34491 -1;34611 -1;36390 -1;36469 -1;36483 -1;36603 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08098 B09408.80;20367 B09408.129;20556 B09408.83;20576 B09408.114;20762 B09408.84;23918 B09408.130;24022 B09408.87;24034 B09408.116;24103 B09408.88;29909 B09408.131;30073 B09408.91;30093 B09408.118;30243 B09408.92;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;29911 B09408.133;30075 B09408.99;30110 B09408.122;30245 B09408.100;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.104;36390 B09408.135;36469 B09408.107;36483 B09408.126;36603 B09408.108;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1670205) 33554432, degreeTerms% "08094 1;08097 -1;20373 -1;20564 -1;20577 -1;20769 -1;23918 -1;24022 -1;24034 -1;24103 -1;29919 -1;30103 -1;30095 -1;30253 -1;34397 -1;34476 -1;34484 -1;34610 -1;29927 -1;30105 -1;30112 -1;30254 -1;34398 -1;34477 -1;34491 -1;34611 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08097 B09408.80;20373 B09408.137;20564 B09408.85;20577 B09408.115;20769 B09408.86;23918 B09408.130;24022 B09408.87;24034 B09408.116;24103 B09408.88;29919 B09408.160;30103 B09408.93;30095 B09408.119;30253 B09408.94;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;29927 B09408.139;30105 B09408.101;30112 B09408.123;30254 B09408.102;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.104;36397 B09408.140;36477 B09408.109;36484 B09408.127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2255297) 67108864, degreeTerms% "08094 1;08096 -1;25314 -1;25493 -1;25485 -1;25591 -1;29909 -1;30073 -1;30093 -1;30243 -1;29919 -1;30103 -1;30095 -1;30253 -1;34397 -1;34476 -1;34484 -1;34610 -1;35460 -1;35510 -1;35515 -1;35593 -1;36390 -1;36469 -1;36483 -1;36603 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08096 B09408.80;25314 B09408.163;25493 B09408.89;25485 B09408.117;25591 B09408.90;29909 B09408.131;30073 B09408.91;30093 B09408.118;30243 B09408.92;29919 B09408.160;30103 B09408.93;30095 B09408.119;30253 B09408.94;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;35460 B09408.143;35510 B09408.105;35515 B09408.125;35593 B09408.106;36390 B09408.135;36469 B09408.107;36483 B09408.126;36603 B09408.108;36397 B09408.140;36477 B09408.109;36484 B09408.127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5465017) 67108864, degreeTerms% "08094 1;08095 -1;25323 -1;25496 -1;25508 -1;25593 -1;29911 -1;30075 -1;30110 -1;30245 -1;29927 -1;30105 -1;30112 -1;30254 -1;34398 -1;34477 -1;34491 -1;34611 -1;35460 -1;35510 -1;35515 -1;35593 -1;36390 -1;36469 -1;36483 -1;36603 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08095 B09408.80;25323 B09408.148;25496 B09408.97;25508 B09408.121;25593 B09408.98;29911 B09408.133;30075 B09408.99;30110 B09408.122;30245 B09408.100;29927 B09408.139;30105 B09408.101;30112 B09408.123;30254 B09408.102;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.104;35460 B09408.143;35510 B09408.105;35515 B09408.125;35593 B09408.106;36390 B09408.135;36469 B09408.107;36483 B09408.126;36603 B09408.108;36397 B09408.140;36477 B09408.109;36484 B09408.127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (141973) 16777216, degreeTerms% "08101 1;08106 -1;17398 -1;17629 -1;20557 -1;20763 -1;20565 -1;20770 -1;24023 -1;24104 -1;25498 -2;25594 -2;30077 -2;30247 -2;30107 -2;30257 -2;34481 -2;34615 -2;35512 -1;35595 -1;36472 -1;36606 -1;36480 -1;36613 -1;36707 -1;36752 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08106 B09408.80;17398 B09408.81;17629 B09408.82;20557 B09408.83;20763 B09408.84;20565 B09408.85;20770 B09408.86;24023 B09408.87;24104 B09408.88;25498 B09408.89;25594 B09408.90;30077 B09408.91;30247 B09408.92;30107 B09408.93;30257 B09408.94;34481 B09408.95;34615 B09408.96;25498 B09408.97;25594 B09408.98;30077 B09408.99;30247 B09408.100;30107 B09408.101;30257 B09408.102;34481 B09408.103;34615 B09408.104;35512 B09408.105;35595 B09408.106;36472 B09408.107;36606 B09408.108;36480 B09408.109;36613 B09408.110;36707 B09408.111;36752 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-714539) 67108864, degreeTerms% "08101 1;08105 -1;17413 -1;17629 -1;20585 -1;20763 -1;20589 -1;20770 -1;24042 -1;24104 -1;25521 -2;25594 -2;30122 -2;30247 -2;30133 -2;30257 -2;34504 -2;34615 -2;35525 -1;35595 -1;36496 -1;36606 -1;36501 -1;36613 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08105 B09408.80;17413 B09408.113;17629 B09408.82;20585 B09408.114;20763 B09408.84;20589 B09408.115;20770 B09408.86;24042 B09408.116;24104 B09408.88;25521 B09408.117;25594 B09408.90;30122 B09408.118;30247 B09408.92;30133 B09408.119;30257 B09408.94;34504 B09408.120;34615 B09408.96;25521 B09408.121;25594 B09408.98;30122 B09408.122;30247 B09408.100;30133 B09408.123;30257 B09408.102;34504 B09408.124;34615 B09408.104;35525 B09408.125;35595 B09408.106;36496 B09408.126;36606 B09408.108;36501 B09408.127;36613 B09408.110;36719 B09408.128;36752 B09408.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (148229) 16777216, degreeTerms% "08101 1;08104 -1;20368 -1;20557 -1;20585 -1;20763 -1;23919 -1;24023 -1;24042 -1;24104 -1;29913 -2;30077 -2;30122 -2;30247 -2;34402 -2;34481 -2;34504 -2;34615 -2;36393 -1;36472 -1;36496 -1;36606 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08104 B09408.80;20368 B09408.129;20557 B09408.83;20585 B09408.114;20763 B09408.84;23919 B09408.130;24023 B09408.87;24042 B09408.116;24104 B09408.88;29913 B09408.131;30077 B09408.91;30122 B09408.118;30247 B09408.92;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;29913 B09408.133;30077 B09408.99;30122 B09408.122;30247 B09408.100;34402 B09408.134;34481 B09408.103;34504 B09408.124;34615 B09408.104;36393 B09408.135;36472 B09408.107;36496 B09408.126;36606 B09408.108;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-820725) 67108864, degreeTerms% "08101 1;08103 -1;20374 -1;20565 -1;20589 -1;20770 -1;23919 -1;24023 -1;24042 -1;24104 -1;29929 -2;30107 -2;30133 -2;30257 -2;34402 -2;34481 -2;34504 -2;34615 -2;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08103 B09408.80;20374 B09408.137;20565 B09408.85;20589 B09408.115;20770 B09408.86;23919 B09408.130;24023 B09408.87;24042 B09408.116;24104 B09408.88;29929 B09408.138;30107 B09408.93;30133 B09408.119;30257 B09408.94;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;29929 B09408.139;30107 B09408.101;30133 B09408.123;30257 B09408.102;34402 B09408.134;34481 B09408.103;34504 B09408.124;34615 B09408.104;36400 B09408.140;36480 B09408.109;36501 B09408.127;36613 B09408.110;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-259959) 33554432, degreeTerms% "08101 1;08102 -1;25325 -1;25498 -1;25521 -1;25594 -1;29913 -1;30077 -1;30122 -1;30247 -1;29929 -1;30107 -1;30133 -1;30257 -1;34402 -1;34481 -1;34504 -1;34615 -1;35462 -1;35512 -1;35525 -1;35595 -1;36393 -1;36472 -1;36496 -1;36606 -1;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08102 B09408.141;25325 B09408.142;25498 B09408.89;25521 B09408.117;25594 B09408.90;29913 B09408.131;30077 B09408.91;30122 B09408.118;30247 B09408.92;29929 B09408.138;30107 B09408.93;30133 B09408.119;30257 B09408.94;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;35462 B09408.143;35512 B09408.105;35525 B09408.125;35595 B09408.106;36393 B09408.135;36472 B09408.107;36496 B09408.126;36606 B09408.108;36400 B09408.140;36480 B09408.109;36501 B09408.127;36613 B09408.110;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-259959) 33554432, degreeTerms% "08101 1;08102 -1;25325 -1;25498 -1;25521 -1;25594 -1;29913 -1;30077 -1;30122 -1;30247 -1;29929 -1;30107 -1;30133 -1;30257 -1;34402 -1;34481 -1;34504 -1;34615 -1;35462 -1;35512 -1;35525 -1;35595 -1;36393 -1;36472 -1;36496 -1;36606 -1;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (752237) 67108864, degreeTerms% "08107 1;08112 -1;17399 -1;17630 -1;20574 -2;20772 -2;24032 -1;24106 -1;25480 -1;25586 -1;30090 -2;30249 -2;34482 -1;34616 -1;25506 -1;25596 -1;30109 -2;30258 -2;34490 -1;34623 -1;35513 -1;35596 -1;36481 -2;36614 -2;36708 -1;36753 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08112 B09408.80;17399 B09408.81;17630 B09408.82;20574 B09408.83;20772 B09408.84;20574 B09408.85;20772 B09408.86;24032 B09408.87;24106 B09408.88;25480 B09408.89;25586 B09408.147;30090 B09408.91;30249 B09408.92;30090 B09408.93;30249 B09408.144;34482 B09408.95;34616 B09408.96;25506 B09408.97;25596 B09408.164;30109 B09408.99;30258 B09408.100;30109 B09408.101;30258 B09408.145;34490 B09408.103;34623 B09408.104;35513 B09408.105;35596 B09408.106;36481 B09408.107;36614 B09408.108;36481 B09408.109;36614 B09408.110;36708 B09408.111;36753 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3922349) 67108864, degreeTerms% "08107 1;08111 -1;17414 -1;17630 -1;20591 -2;20772 -2;24045 -1;24106 -1;25512 -1;25586 -1;30124 -2;30249 -2;34505 -1;34616 -1;25522 -1;25596 -1;30135 -2;30258 -2;34510 -1;34623 -1;35526 -1;35596 -1;36502 -2;36614 -2;36720 -1;36753 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08111 B09408.80;17414 B09408.113;17630 B09408.82;20591 B09408.114;20772 B09408.84;20591 B09408.115;20772 B09408.86;24045 B09408.116;24106 B09408.88;25512 B09408.117;25586 B09408.147;30124 B09408.118;30249 B09408.92;30124 B09408.119;30249 B09408.144;34505 B09408.120;34616 B09408.96;25522 B09408.121;25596 B09408.164;30135 B09408.122;30258 B09408.100;30135 B09408.123;30258 B09408.145;34510 B09408.124;34623 B09408.104;35526 B09408.125;35596 B09408.106;36502 B09408.126;36614 B09408.108;36502 B09408.127;36614 B09408.110;36720 B09408.128;36753 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (497305) 67108864, degreeTerms% "08107 1;08110 -1;20376 -1;20574 -1;20591 -1;20772 -1;23922 -1;24032 -1;24045 -1;24106 -1;29915 -1;30090 -1;30124 -1;30249 -1;34403 -1;34482 -1;34505 -1;34616 -1;29931 -1;30109 -1;30135 -1;30258 -1;34410 -1;34490 -1;34510 -1;34623 -1;36401 -1;36481 -1;36502 -1;36614 -1;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08110 B09408.146;20376 B09408.129;20574 B09408.83;20591 B09408.114;20772 B09408.84;23922 B09408.130;24032 B09408.87;24045 B09408.116;24106 B09408.88;29915 B09408.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;29931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.104;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (497305) 67108864, degreeTerms% "08107 1;08110 -1;20376 -1;20574 -1;20591 -1;20772 -1;23922 -1;24032 -1;24045 -1;24106 -1;29915 -1;30090 -1;30124 -1;30249 -1;34403 -1;34482 -1;34505 -1;34616 -1;29931 -1;30109 -1;30135 -1;30258 -1;34410 -1;34490 -1;34510 -1;34623 -1;36401 -1;36481 -1;36502 -1;36614 -1;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08110 B09408.146;20376 B09408.129;20574 B09408.83;20591 B09408.114;20772 B09408.84;23922 B09408.130;24032 B09408.87;24045 B09408.116;24106 B09408.88;29915 B09408.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;29931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.104;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1987383) 67108864, degreeTerms% "08107 1;08109 -1;25310 -1;25480 -1;25512 -1;25586 -1;29915 -2;30090 -2;30124 -2;30249 -2;34403 -1;34482 -1;34505 -1;34616 -1;35463 -1;35513 -1;35526 -1;35596 -1;36401 -2;36481 -2;36502 -2;36614 -2;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08109 B09408.80;25310 B09408.142;25480 B09408.89;25512 B09408.117;25586 B09408.147;29915 B09408.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;29915 B09408.138;30090 B09408.93;30124 B09408.119;30249 B09408.144;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;35463 B09408.143;35513 B09408.105;35526 B09408.125;35596 B09408.106;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36401 B09408.140;36481 B09408.109;36502 B09408.127;36614 B09408.110;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1116051) 33554432, degreeTerms% "08107 1;08108 -1;25326 -1;25506 -1;25522 -1;25596 -1;29931 -2;30109 -2;30135 -2;30258 -2;34410 -1;34490 -1;34510 -1;34623 -1;35463 -1;35513 -1;35526 -1;35596 -1;36401 -2;36481 -2;36502 -2;36614 -2;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08108 B09408.80;25326 B09408.148;25506 B09408.97;25522 B09408.121;25596 B09408.164;29931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;29931 B09408.139;30109 B09408.101;30135 B09408.123;30258 B09408.145;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.104;35463 B09408.143;35513 B09408.105;35526 B09408.125;35596 B09408.106;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36401 B09408.140;36481 B09408.109;36502 B09408.127;36614 B09408.110;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (759051) 33554432, degreeTerms% "08113 1;08117 -1;17400 -1;17631 -1;20575 -2;20773 -2;24033 -1;24107 -1;25483 -2;25589 -2;30092 -4;30251 -4;34483 -2;34617 -2;35514 -1;35597 -1;36482 -2;36615 -2;36709 -1;36754 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08117 B09408.80;17400 B09408.81;17631 B09408.82;20575 B09408.83;20773 B09408.84;20575 B09408.85;20773 B09408.86;24033 B09408.87;24107 B09408.88;25483 B09408.89;25589 B09408.147;30092 B09408.91;30251 B09408.92;30092 B09408.93;30251 B09408.144;34483 B09408.95;34617 B09408.96;25483 B09408.97;25589 B09408.164;30092 B09408.99;30251 B09408.100;30092 B09408.101;30251 B09408.145;34483 B09408.103;34617 B09408.104;35514 B09408.105;35597 B09408.106;36482 B09408.107;36615 B09408.108;36482 B09408.109;36615 B09408.110;36709 B09408.111;36754 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (783235) 67108864, degreeTerms% "08113 1;08116 -1;17415 -1;17631 -1;20592 -2;20773 -2;24046 -1;24107 -1;25514 -2;25589 -2;30126 -4;30251 -4;34506 -2;34617 -2;35527 -1;35597 -1;36503 -2;36615 -2;36721 -1;36754 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08116 B09408.80;17415 B09408.113;17631 B09408.82;20592 B09408.114;20773 B09408.84;20592 B09408.115;20773 B09408.86;24046 B09408.116;24107 B09408.88;25514 B09408.117;25589 B09408.147;30126 B09408.118;30251 B09408.92;30126 B09408.119;30251 B09408.144;34506 B09408.120;34617 B09408.96;25514 B09408.121;25589 B09408.164;30126 B09408.122;30251 B09408.100;30126 B09408.123;30251 B09408.145;34506 B09408.124;34617 B09408.104;35527 B09408.125;35597 B09408.106;36503 B09408.126;36615 B09408.108;36503 B09408.127;36615 B09408.110;36721 B09408.128;36754 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-273481) 67108864, degreeTerms% "08113 1;08115 -1;20377 -1;20575 -1;20592 -1;20773 -1;23923 -1;24033 -1;24046 -1;24107 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -2;34483 -2;34506 -2;34617 -2;36402 -1;36482 -1;36503 -1;36615 -1;36687 -1;36709 -1;36721 -1;36754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08115 B09408.146;20377 B09408.129;20575 B09408.83;20592 B09408.114;20773 B09408.84;23923 B09408.130;24033 B09408.87;24046 B09408.116;24107 B09408.88;29917 B09408.131;30092 B09408.91;30126 B09408.118;30251 B09408.92;34404 B09408.132;34483 B09408.95;34506 B09408.120;34617 B09408.96;29917 B09408.133;30092 B09408.99;30126 B09408.122;30251 B09408.100;34404 B09408.134;34483 B09408.103;34506 B09408.124;34617 B09408.104;36402 B09408.135;36482 B09408.107;36503 B09408.126;36615 B09408.108;36687 B09408.136;36709 B09408.111;36721 B09408.128;36754 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-273481) 67108864, degreeTerms% "08113 1;08115 -1;20377 -1;20575 -1;20592 -1;20773 -1;23923 -1;24033 -1;24046 -1;24107 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -2;34483 -2;34506 -2;34617 -2;36402 -1;36482 -1;36503 -1;36615 -1;36687 -1;36709 -1;36721 -1;36754 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1960877) 67108864, degreeTerms% "08113 1;08114 -1;25312 -1;25483 -1;25514 -1;25589 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -1;34483 -1;34506 -1;34617 -1;35464 -1;35514 -1;35527 -1;35597 -1;36402 -2;36482 -2;36503 -2;36615 -2;36687 -1;36709 -1;36721 -1;36754 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08114 B09408.141;25312 B09408.142;25483 B09408.89;25514 B09408.117;25589 B09408.147;29917 B09408.131;30092 B09408.91;30126 B09408.118;30251 B09408.92;29917 B09408.138;30092 B09408.93;30126 B09408.119;30251 B09408.144;34404 B09408.132;34483 B09408.95;34506 B09408.120;34617 B09408.96;35464 B09408.143;35514 B09408.105;35527 B09408.125;35597 B09408.106;36402 B09408.135;36482 B09408.107;36503 B09408.126;36615 B09408.108;36402 B09408.140;36482 B09408.109;36503 B09408.127;36615 B09408.110;36687 B09408.136;36709 B09408.111;36721 B09408.128;36754 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1960877) 67108864, degreeTerms% "08113 1;08114 -1;25312 -1;25483 -1;25514 -1;25589 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -1;34483 -1;34506 -1;34617 -1;35464 -1;35514 -1;35527 -1;35597 -1;36402 -2;36482 -2;36503 -2;36615 -2;36687 -1;36709 -1;36721 -1;36754 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-793553) 67108864, degreeTerms% "08118 1;08122 -1;17403 -1;17632 -1;20578 -2;20774 -2;24035 -1;24108 -1;25484 -1;25590 -1;30094 -2;30252 -2;34485 -1;34618 -1;25509 -1;25597 -1;30113 -2;30259 -2;34493 -1;34624 -1;35516 -1;35598 -1;36485 -2;36616 -2;36713 -1;36755 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08122 B09408.149;17403 B09408.81;17632 B09408.82;20578 B09408.83;20774 B09408.84;20578 B09408.85;20774 B09408.86;24035 B09408.87;24108 B09408.88;25484 B09408.89;25590 B09408.147;30094 B09408.91;30252 B09408.92;30094 B09408.93;30252 B09408.144;34485 B09408.95;34618 B09408.96;25509 B09408.97;25597 B09408.164;30113 B09408.99;30259 B09408.100;30113 B09408.101;30259 B09408.145;34493 B09408.103;34624 B09408.104;35516 B09408.105;35598 B09408.106;36485 B09408.107;36616 B09408.108;36485 B09408.109;36616 B09408.110;36713 B09408.111;36755 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-793553) 67108864, degreeTerms% "08118 1;08122 -1;17403 -1;17632 -1;20578 -2;20774 -2;24035 -1;24108 -1;25484 -1;25590 -1;30094 -2;30252 -2;34485 -1;34618 -1;25509 -1;25597 -1;30113 -2;30259 -2;34493 -1;34624 -1;35516 -1;35598 -1;36485 -2;36616 -2;36713 -1;36755 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1062213) 67108864, degreeTerms% "08118 1;08121 -1;20378 -1;20578 -2;20774 -1;23924 -1;24035 -2;24108 -1;29918 -1;30094 -2;30252 -1;34405 -1;34485 -2;34618 -1;29932 -1;30113 -2;30259 -1;34411 -1;34493 -2;34624 -1;36403 -1;36485 -2;36616 -1;36688 -1;36713 -2;36755 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08121 B09408.146;20378 B09408.129;20578 B09408.83;20578 B09408.114;20774 B09408.84;23924 B09408.130;24035 B09408.87;24035 B09408.116;24108 B09408.88;29918 B09408.131;30094 B09408.91;30094 B09408.118;30252 B09408.92;34405 B09408.132;34485 B09408.95;34485 B09408.120;34618 B09408.96;29932 B09408.133;30113 B09408.99;30113 B09408.122;30259 B09408.100;34411 B09408.134;34493 B09408.103;34493 B09408.124;34624 B09408.104;36403 B09408.135;36485 B09408.107;36485 B09408.126;36616 B09408.108;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1062213) 67108864, degreeTerms% "08118 1;08121 -1;20378 -1;20578 -2;20774 -1;23924 -1;24035 -2;24108 -1;29918 -1;30094 -2;30252 -1;34405 -1;34485 -2;34618 -1;29932 -1;30113 -2;30259 -1;34411 -1;34493 -2;34624 -1;36403 -1;36485 -2;36616 -1;36688 -1;36713 -2;36755 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (84223) 4194304, degreeTerms% "08118 1;08120 -1;25313 -1;25484 -2;25590 -1;29918 -2;30094 -4;30252 -2;34405 -1;34485 -2;34618 -1;35465 -1;35516 -2;35598 -1;36403 -2;36485 -4;36616 -2;36688 -1;36713 -2;36755 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08120 B09408.80;25313 B09408.142;25484 B09408.89;25484 B09408.117;25590 B09408.147;29918 B09408.131;30094 B09408.91;30094 B09408.118;30252 B09408.92;29918 B09408.138;30094 B09408.93;30094 B09408.119;30252 B09408.144;34405 B09408.132;34485 B09408.95;34485 B09408.120;34618 B09408.96;35465 B09408.143;35516 B09408.105;35516 B09408.125;35598 B09408.106;36403 B09408.135;36485 B09408.107;36485 B09408.126;36616 B09408.108;36403 B09408.140;36485 B09408.109;36485 B09408.127;36616 B09408.110;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-979329) 33554432, degreeTerms% "08118 1;08119 -1;25327 -1;25509 -2;25597 -1;29932 -2;30113 -4;30259 -2;34411 -1;34493 -2;34624 -1;35465 -1;35516 -2;35598 -1;36403 -2;36485 -4;36616 -2;36688 -1;36713 -2;36755 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08119 B09408.80;25327 B09408.148;25509 B09408.97;25509 B09408.121;25597 B09408.164;29932 B09408.133;30113 B09408.99;30113 B09408.122;30259 B09408.100;29932 B09408.139;30113 B09408.101;30113 B09408.123;30259 B09408.145;34411 B09408.134;34493 B09408.103;34493 B09408.124;34624 B09408.104;35465 B09408.143;35516 B09408.105;35516 B09408.125;35598 B09408.106;36403 B09408.135;36485 B09408.107;36485 B09408.126;36616 B09408.108;36403 B09408.140;36485 B09408.109;36485 B09408.127;36616 B09408.110;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (788371) 16777216, degreeTerms% "08123 1;08126 -1;17404 -1;17633 -1;20579 -2;20775 -2;24036 -1;24109 -1;25486 -1;25593 -2;30096 -2;30254 -4;34486 -1;34619 -2;25507 -1;30111 -2;34492 -1;35517 -1;35599 -1;36486 -2;36617 -2;36714 -1;36756 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08126 B09408.165;17404 B09408.81;17633 B09408.82;20579 B09408.83;20775 B09408.84;20579 B09408.85;20775 B09408.86;24036 B09408.87;24109 B09408.88;25486 B09408.89;25593 B09408.147;30096 B09408.91;30254 B09408.92;30096 B09408.93;30254 B09408.144;34486 B09408.95;34619 B09408.96;25507 B09408.97;25593 B09408.166;30111 B09408.99;30254 B09408.167;30111 B09408.101;30254 B09408.153;34492 B09408.103;34619 B09408.168;35517 B09408.105;35599 B09408.106;36486 B09408.107;36617 B09408.108;36486 B09408.109;36617 B09408.110;36714 B09408.111;36756 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (788371) 16777216, degreeTerms% "08123 1;08126 -1;17404 -1;17633 -1;20579 -2;20775 -2;24036 -1;24109 -1;25507 -1;25593 -2;30111 -2;30254 -4;34492 -1;34619 -2;25486 -1;30096 -2;34486 -1;35517 -1;35599 -1;36486 -2;36617 -2;36714 -1;36756 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08126 B09408.165;17404 B09408.81;17633 B09408.82;20579 B09408.83;20775 B09408.84;20579 B09408.85;20775 B09408.86;24036 B09408.87;24109 B09408.88;25486 B09408.89;25593 B09408.147;30096 B09408.91;30254 B09408.92;30096 B09408.93;30254 B09408.144;34486 B09408.95;34619 B09408.96;25507 B09408.97;25593 B09408.166;30111 B09408.99;30254 B09408.167;30111 B09408.101;30254 B09408.153;34492 B09408.103;34619 B09408.168;35517 B09408.105;35599 B09408.106;36486 B09408.107;36617 B09408.108;36486 B09408.109;36617 B09408.110;36714 B09408.111;36756 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1845629) 67108864, degreeTerms% "08123 1;08125 -1;20379 -1;20579 -2;20775 -1;23925 -1;24036 -2;24109 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -2;34486 -2;34492 -2;34619 -2;36404 -1;36486 -2;36617 -1;36689 -1;36714 -2;36756 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08125 B09408.146;20379 B09408.129;20579 B09408.83;20579 B09408.169;20775 B09408.84;23925 B09408.130;24036 B09408.87;24036 B09408.170;24109 B09408.88;29920 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;29920 B09408.171;30111 B09408.99;30096 B09408.122;30254 B09408.167;34406 B09408.172;34492 B09408.103;34486 B09408.124;34619 B09408.168;36404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1845629) 67108864, degreeTerms% "08123 1;08125 -1;20379 -1;20579 -2;20775 -1;23925 -1;24036 -2;24109 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -2;34486 -2;34492 -2;34619 -2;36404 -1;36486 -2;36617 -1;36689 -1;36714 -2;36756 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1830701) 67108864, degreeTerms% "08123 1;08124 -1;25315 -1;25486 -1;25507 -1;25593 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -1;34486 -1;34492 -1;34619 -1;35466 -1;35517 -2;35599 -1;36404 -2;36486 -4;36617 -2;36689 -1;36714 -2;36756 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08124 B09408.165;25315 B09408.142;25486 B09408.89;25507 B09408.117;25593 B09408.147;29920 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;29920 B09408.138;30096 B09408.93;30111 B09408.119;30254 B09408.144;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;35466 B09408.143;35517 B09408.105;35517 B09408.175;35599 B09408.106;36404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36404 B09408.140;36486 B09408.109;36486 B09408.176;36617 B09408.110;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1830701) 67108864, degreeTerms% "08123 1;08124 -1;25315 -1;25507 -1;25486 -1;25593 -1;29920 -2;30111 -2;30096 -2;30254 -2;34406 -1;34492 -1;34486 -1;34619 -1;35466 -1;35517 -2;35599 -1;36404 -2;36486 -4;36617 -2;36689 -1;36714 -2;36756 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08124 B09408.165;25315 B09408.142;25486 B09408.89;25507 B09408.117;25593 B09408.147;29920 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;29920 B09408.138;30096 B09408.93;30111 B09408.119;30254 B09408.144;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;35466 B09408.143;35517 B09408.105;35517 B09408.175;35599 B09408.106;36404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36404 B09408.140;36486 B09408.109;36486 B09408.176;36617 B09408.110;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-377345) 67108864, degreeTerms% "08127 1;08132 -1;17405 -1;17634 -1;20580 -2;20776 -2;24037 -1;24110 -1;25488 -1;25595 -1;30098 -2;30256 -2;34489 -1;34622 -1;25511 -1;25598 -1;30115 -2;30261 -2;34496 -1;34627 -1;35520 -1;35602 -1;36490 -2;36621 -2;36715 -1;36757 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08132 B09408.80;17405 B09408.81;17634 B09408.82;20580 B09408.83;20776 B09408.84;20580 B09408.85;20776 B09408.86;24037 B09408.87;24110 B09408.88;25488 B09408.89;25595 B09408.147;30098 B09408.91;30256 B09408.92;30098 B09408.93;30256 B09408.144;34489 B09408.95;34622 B09408.96;25511 B09408.97;25598 B09408.98;30115 B09408.99;30261 B09408.100;30115 B09408.101;30261 B09408.145;34496 B09408.103;34627 B09408.104;35520 B09408.105;35602 B09408.106;36490 B09408.107;36621 B09408.108;36490 B09408.109;36621 B09408.110;36715 B09408.111;36757 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-139343) 8388608, degreeTerms% "08127 1;08131 -1;17416 -1;17634 -1;20593 -2;20776 -2;24047 -1;24110 -1;25516 -1;25595 -1;30128 -2;30256 -2;34509 -1;34622 -1;25524 -1;25598 -1;30137 -2;30261 -2;34513 -1;34627 -1;35530 -1;35602 -1;36507 -2;36621 -2;36722 -1;36757 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08131 B09408.80;17416 B09408.113;17634 B09408.82;20593 B09408.114;20776 B09408.84;20593 B09408.115;20776 B09408.86;24047 B09408.116;24110 B09408.88;25516 B09408.117;25595 B09408.147;30128 B09408.118;30256 B09408.92;30128 B09408.119;30256 B09408.144;34509 B09408.120;34622 B09408.96;25524 B09408.121;25598 B09408.98;30137 B09408.122;30261 B09408.100;30137 B09408.123;30261 B09408.145;34513 B09408.124;34627 B09408.104;35530 B09408.125;35602 B09408.106;36507 B09408.126;36621 B09408.108;36507 B09408.127;36621 B09408.110;36722 B09408.128;36757 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (749331) 67108864, degreeTerms% "08127 1;08130 -1;20380 -1;20580 -1;20593 -1;20776 -1;23926 -1;24037 -1;24047 -1;24110 -1;29922 -1;30098 -1;30128 -1;30256 -1;34409 -1;34489 -1;34509 -1;34622 -1;29934 -1;30115 -1;30137 -1;30261 -1;34414 -1;34496 -1;34513 -1;34627 -1;36408 -1;36490 -1;36507 -1;36621 -1;36690 -1;36715 -1;36722 -1;36757 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08130 B09408.146;20380 B09408.129;20580 B09408.83;20593 B09408.114;20776 B09408.84;23926 B09408.130;24037 B09408.87;24047 B09408.116;24110 B09408.88;29922 B09408.131;30098 B09408.91;30128 B09408.118;30256 B09408.92;34409 B09408.132;34489 B09408.95;34509 B09408.120;34622 B09408.96;29934 B09408.133;30115 B09408.99;30137 B09408.122;30261 B09408.100;34414 B09408.134;34496 B09408.103;34513 B09408.124;34627 B09408.104;36408 B09408.135;36490 B09408.107;36507 B09408.126;36621 B09408.108;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (749331) 67108864, degreeTerms% "08127 1;08130 -1;20380 -1;20580 -1;20593 -1;20776 -1;23926 -1;24037 -1;24047 -1;24110 -1;29922 -1;30098 -1;30128 -1;30256 -1;34409 -1;34489 -1;34509 -1;34622 -1;29934 -1;30115 -1;30137 -1;30261 -1;34414 -1;34496 -1;34513 -1;34627 -1;36408 -1;36490 -1;36507 -1;36621 -1;36690 -1;36715 -1;36722 -1;36757 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (70441) 4194304, degreeTerms% "08127 1;08129 -1;25317 -1;25488 -1;25516 -1;25595 -1;29922 -2;30098 -2;30128 -2;30256 -2;34409 -1;34489 -1;34509 -1;34622 -1;35469 -1;35520 -1;35530 -1;35602 -1;36408 -2;36490 -2;36507 -2;36621 -2;36690 -1;36715 -1;36722 -1;36757 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08129 B09408.80;25317 B09408.142;25488 B09408.89;25516 B09408.117;25595 B09408.147;29922 B09408.131;30098 B09408.91;30128 B09408.118;30256 B09408.92;29922 B09408.138;30098 B09408.93;30128 B09408.119;30256 B09408.144;34409 B09408.132;34489 B09408.95;34509 B09408.120;34622 B09408.96;35469 B09408.143;35520 B09408.105;35530 B09408.125;35602 B09408.106;36408 B09408.135;36490 B09408.107;36507 B09408.126;36621 B09408.108;36408 B09408.140;36490 B09408.109;36507 B09408.127;36621 B09408.110;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (535071) 67108864, degreeTerms% "08127 1;08128 -1;25329 -1;25511 -1;25524 -1;25598 -1;29934 -2;30115 -2;30137 -2;30261 -2;34414 -1;34496 -1;34513 -1;34627 -1;35469 -1;35520 -1;35530 -1;35602 -1;36408 -2;36490 -2;36507 -2;36621 -2;36690 -1;36715 -1;36722 -1;36757 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08128 B09408.80;25329 B09408.148;25511 B09408.97;25524 B09408.121;25598 B09408.98;29934 B09408.133;30115 B09408.99;30137 B09408.122;30261 B09408.100;29934 B09408.139;30115 B09408.101;30137 B09408.123;30261 B09408.145;34414 B09408.134;34496 B09408.103;34513 B09408.124;34627 B09408.104;35469 B09408.143;35520 B09408.105;35530 B09408.125;35602 B09408.106;36408 B09408.135;36490 B09408.107;36507 B09408.126;36621 B09408.108;36408 B09408.140;36490 B09408.109;36507 B09408.127;36621 B09408.110;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-673471) 67108864, degreeTerms% "08133 1;08136 -1;17417 -1;17635 -1;20595 -2;20777 -2;24049 -1;24111 -1;25527 -2;25599 -2;30142 -4;30264 -4;34520 -2;34634 -2;35534 -1;35606 -1;36514 -2;36628 -2;36723 -1;36758 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08136 B09408.149;17417 B09408.81;17635 B09408.82;20595 B09408.83;20777 B09408.84;20595 B09408.85;20777 B09408.86;24049 B09408.87;24111 B09408.88;25527 B09408.89;25599 B09408.90;30142 B09408.91;30264 B09408.92;30142 B09408.93;30264 B09408.144;34520 B09408.95;34634 B09408.96;25527 B09408.97;25599 B09408.98;30142 B09408.99;30264 B09408.100;30142 B09408.101;30264 B09408.145;34520 B09408.103;34634 B09408.104;35534 B09408.105;35606 B09408.106;36514 B09408.107;36628 B09408.108;36514 B09408.109;36628 B09408.110;36723 B09408.111;36758 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-673471) 67108864, degreeTerms% "08133 1;08136 -1;17417 -1;17635 -1;20595 -2;20777 -2;24049 -1;24111 -1;25527 -2;25599 -2;30142 -4;30264 -4;34520 -2;34634 -2;35534 -1;35606 -1;36514 -2;36628 -2;36723 -1;36758 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (248441) 67108864, degreeTerms% "08133 1;08135 -1;20382 -1;20595 -2;20777 -1;23928 -1;24049 -2;24111 -1;29939 -2;30142 -4;30264 -2;34421 -2;34520 -4;34634 -2;36415 -1;36514 -2;36628 -1;36691 -1;36723 -2;36758 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08135 B09408.146;20382 B09408.129;20595 B09408.83;20595 B09408.114;20777 B09408.84;23928 B09408.130;24049 B09408.87;24049 B09408.116;24111 B09408.88;29939 B09408.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;29939 B09408.133;30142 B09408.99;30142 B09408.122;30264 B09408.100;34421 B09408.134;34520 B09408.103;34520 B09408.124;34634 B09408.104;36415 B09408.135;36514 B09408.107;36514 B09408.126;36628 B09408.108;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (248441) 67108864, degreeTerms% "08133 1;08135 -1;20382 -1;20595 -2;20777 -1;23928 -1;24049 -2;24111 -1;29939 -2;30142 -4;30264 -2;34421 -2;34520 -4;34634 -2;36415 -1;36514 -2;36628 -1;36691 -1;36723 -2;36758 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (13567) 16777216, degreeTerms% "08133 1;08134 -1;25332 -1;25527 -2;25599 -1;29939 -2;30142 -4;30264 -2;34421 -1;34520 -2;34634 -1;35473 -1;35534 -2;35606 -1;36415 -2;36514 -4;36628 -2;36691 -1;36723 -2;36758 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08134 B09408.141;25332 B09408.142;25527 B09408.89;25527 B09408.117;25599 B09408.90;29939 B09408.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;29939 B09408.138;30142 B09408.93;30142 B09408.119;30264 B09408.144;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;35473 B09408.143;35534 B09408.105;35534 B09408.125;35606 B09408.106;36415 B09408.135;36514 B09408.107;36514 B09408.126;36628 B09408.108;36415 B09408.140;36514 B09408.109;36514 B09408.127;36628 B09408.110;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (13567) 16777216, degreeTerms% "08133 1;08134 -1;25332 -1;25527 -2;25599 -1;29939 -2;30142 -4;30264 -2;34421 -1;34520 -2;34634 -1;35473 -1;35534 -2;35606 -1;36415 -2;36514 -4;36628 -2;36691 -1;36723 -2;36758 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08134 B09408.141;25332 B09408.142;25527 B09408.89;25527 B09408.117;25599 B09408.90;29939 B09408.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;29939 B09408.138;30142 B09408.93;30142 B09408.119;30264 B09408.144;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;35473 B09408.143;35534 B09408.105;35534 B09408.125;35606 B09408.106;36415 B09408.135;36514 B09408.107;36514 B09408.126;36628 B09408.108;36415 B09408.140;36514 B09408.109;36514 B09408.127;36628 B09408.110;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1532647) 67108864, degreeTerms% "08137 1;08140 -1;17418 -1;17636 -1;20598 -2;20779 -2;24053 -1;24113 -1;25528 -2;25601 -2;30145 -4;30266 -4;34521 -2;34635 -2;35535 -1;35607 -1;36515 -2;36629 -2;36724 -1;36759 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08140 B09408.177;17418 B09408.178;17636 B09408.179;20598 B09408.180;20779 B09408.181;20598 B09408.182;20779 B09408.183;24053 B09408.184;24113 B09408.185;25528 B09408.186;25601 B09408.187;30145 B09408.188;30266 B09408.189;30145 B09408.190;30266 B09408.191;34521 B09408.192;34635 B09408.193;25528 B09408.194;25601 B09408.195;30145 B09408.196;30266 B09408.197;30145 B09408.198;30266 B09408.199;34521 B09408.200;34635 B09408.201;35535 B09408.202;35607 B09408.203;36515 B09408.204;36629 B09408.205;36515 B09408.206;36629 B09408.207;36724 B09408.208;36759 B09408.209"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1532647) 67108864, degreeTerms% "08137 1;08140 -1;17418 -1;17636 -1;20598 -2;20779 -2;24053 -1;24113 -1;25528 -2;25601 -2;30145 -4;30266 -4;34521 -2;34635 -2;35535 -1;35607 -1;36515 -2;36629 -2;36724 -1;36759 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1606745) 67108864, degreeTerms% "08137 1;08139 -1;20385 -1;20598 -2;20779 -1;23932 -1;24053 -2;24113 -1;29942 -2;30145 -4;30266 -2;34422 -2;34521 -4;34635 -2;36416 -1;36515 -2;36629 -1;36692 -1;36724 -2;36759 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08139 B09408.210;20385 B09408.211;20598 B09408.180;20598 B09408.212;20779 B09408.181;23932 B09408.213;24053 B09408.184;24053 B09408.214;24113 B09408.185;29942 B09408.215;30145 B09408.188;30145 B09408.216;30266 B09408.189;34422 B09408.217;34521 B09408.192;34521 B09408.218;34635 B09408.193;29942 B09408.219;30145 B09408.196;30145 B09408.220;30266 B09408.197;34422 B09408.221;34521 B09408.200;34521 B09408.222;34635 B09408.201;36416 B09408.223;36515 B09408.204;36515 B09408.224;36629 B09408.205;36692 B09408.225;36724 B09408.208;36724 B09408.226;36759 B09408.209"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1606745) 67108864, degreeTerms% "08137 1;08139 -1;20385 -1;20598 -2;20779 -1;23932 -1;24053 -2;24113 -1;29942 -2;30145 -4;30266 -2;34422 -2;34521 -4;34635 -2;36416 -1;36515 -2;36629 -1;36692 -1;36724 -2;36759 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1324853) 67108864, degreeTerms% "08137 1;08138 -1;25333 -1;25528 -2;25601 -1;29942 -2;30145 -4;30266 -2;34422 -1;34521 -2;34635 -1;35474 -1;35535 -2;35607 -1;36416 -2;36515 -4;36629 -2;36692 -1;36724 -2;36759 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08138 B09408.227;25333 B09408.228;25528 B09408.186;25528 B09408.229;25601 B09408.187;29942 B09408.215;30145 B09408.188;30145 B09408.216;30266 B09408.189;29942 B09408.230;30145 B09408.190;30145 B09408.231;30266 B09408.191;34422 B09408.217;34521 B09408.192;34521 B09408.218;34635 B09408.193;35474 B09408.232;35535 B09408.202;35535 B09408.233;35607 B09408.203;36416 B09408.223;36515 B09408.204;36515 B09408.224;36629 B09408.205;36416 B09408.234;36515 B09408.206;36515 B09408.235;36629 B09408.207;36692 B09408.225;36724 B09408.208;36724 B09408.226;36759 B09408.209"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1324853) 67108864, degreeTerms% "08137 1;08138 -1;25333 -1;25528 -2;25601 -1;29942 -2;30145 -4;30266 -2;34422 -1;34521 -2;34635 -1;35474 -1;35535 -2;35607 -1;36416 -2;36515 -4;36629 -2;36692 -1;36724 -2;36759 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-364533) 33554432, degreeTerms% "08141 1;08146 -1;17419 -1;17637 -1;20599 -1;20780 -1;20600 -1;20781 -1;24054 -1;24114 -1;25530 -2;25602 -2;30146 -2;30267 -2;30149 -2;30268 -2;34523 -2;34637 -2;35537 -1;35609 -1;36517 -1;36631 -1;36518 -1;36632 -1;36726 -1;36761 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08146 B09408.236;17419 B09408.178;17637 B09408.179;20599 B09408.180;20780 B09408.181;20600 B09408.182;20781 B09408.183;24054 B09408.184;24114 B09408.185;25530 B09408.186;25602 B09408.237;30146 B09408.188;30267 B09408.189;30149 B09408.190;30268 B09408.238;34523 B09408.192;34637 B09408.193;25530 B09408.194;25602 B09408.239;30146 B09408.196;30267 B09408.197;30149 B09408.198;30268 B09408.240;34523 B09408.200;34637 B09408.201;35537 B09408.202;35609 B09408.203;36517 B09408.204;36631 B09408.205;36518 B09408.206;36632 B09408.207;36726 B09408.208;36761 B09408.209"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-830483) 67108864, degreeTerms% "08141 1;08145 -1;17422 -1;17637 -1;20603 -1;20780 -1;20604 -1;20781 -1;24057 -1;24114 -1;25534 -2;25602 -2;30151 -2;30267 -2;30153 -2;30268 -2;34526 -2;34637 -2;35539 -1;35609 -1;36520 -1;36631 -1;36521 -1;36632 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08145 B09408.236;17422 B09408.241;17637 B09408.179;20603 B09408.212;20780 B09408.181;20604 B09408.242;20781 B09408.183;24057 B09408.214;24114 B09408.185;25534 B09408.229;25602 B09408.237;30151 B09408.216;30267 B09408.189;30153 B09408.231;30268 B09408.238;34526 B09408.218;34637 B09408.193;25534 B09408.243;25602 B09408.239;30151 B09408.220;30267 B09408.197;30153 B09408.244;30268 B09408.240;34526 B09408.222;34637 B09408.201;35539 B09408.233;35609 B09408.203;36520 B09408.224;36631 B09408.205;36521 B09408.235;36632 B09408.207;36728 B09408.226;36761 B09408.209"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-657345) 67108864, degreeTerms% "08141 1;08144 -1;20386 -1;20599 -1;20603 -1;20780 -1;23933 -1;24054 -1;24057 -1;24114 -1;29943 -2;30146 -2;30151 -2;30267 -2;34423 -2;34523 -2;34526 -2;34637 -2;36417 -1;36517 -1;36520 -1;36631 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08144 B09408.236;20386 B09408.211;20599 B09408.180;20603 B09408.212;20780 B09408.181;23933 B09408.213;24054 B09408.184;24057 B09408.214;24114 B09408.185;29943 B09408.215;30146 B09408.188;30151 B09408.216;30267 B09408.189;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B09408.193;29943 B09408.219;30146 B09408.196;30151 B09408.220;30267 B09408.197;34423 B09408.221;34523 B09408.200;34526 B09408.222;34637 B09408.201;36417 B09408.223;36517 B09408.204;36520 B09408.224;36631 B09408.205;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-569625) 67108864, degreeTerms% "08141 1;08143 -1;20387 -1;20600 -1;20604 -1;20781 -1;23933 -1;24054 -1;24057 -1;24114 -1;29945 -2;30149 -2;30153 -2;30268 -2;34423 -2;34523 -2;34526 -2;34637 -2;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08143 B09408.236;20387 B09408.245;20600 B09408.182;20604 B09408.242;20781 B09408.183;23933 B09408.213;24054 B09408.184;24057 B09408.214;24114 B09408.185;29945 B09408.230;30149 B09408.190;30153 B09408.231;30268 B09408.238;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B09408.193;29945 B09408.246;30149 B09408.198;30153 B09408.244;30268 B09408.240;34423 B09408.221;34523 B09408.200;34526 B09408.222;34637 B09408.201;36418 B09408.234;36518 B09408.206;36521 B09408.235;36632 B09408.207;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351075) 67108864, degreeTerms% "08141 1;08142 -1;25335 -1;25530 -1;25534 -1;25602 -1;29943 -1;30146 -1;30151 -1;30267 -1;29945 -1;30149 -1;30153 -1;30268 -1;34423 -1;34523 -1;34526 -1;34637 -1;35475 -1;35537 -1;35539 -1;35609 -1;36417 -1;36517 -1;36520 -1;36631 -1;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08142 B09408.227;25335 B09408.228;25530 B09408.186;25534 B09408.229;25602 B09408.237;29943 B09408.215;30146 B09408.188;30151 B09408.216;30267 B09408.189;29945 B09408.230;30149 B09408.190;30153 B09408.231;30268 B09408.238;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B09408.193;35475 B09408.232;35537 B09408.202;35539 B09408.233;35609 B09408.203;36417 B09408.223;36517 B09408.204;36520 B09408.224;36631 B09408.205;36418 B09408.234;36518 B09408.206;36521 B09408.235;36632 B09408.207;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-351075) 67108864, degreeTerms% "08141 1;08142 -1;25335 -1;25530 -1;25534 -1;25602 -1;29943 -1;30146 -1;30151 -1;30267 -1;29945 -1;30149 -1;30153 -1;30268 -1;34423 -1;34523 -1;34526 -1;34637 -1;35475 -1;35537 -1;35539 -1;35609 -1;36417 -1;36517 -1;36520 -1;36631 -1;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-119019) 67108864, degreeTerms% "08147 1;08152 -1;17420 -1;17638 -1;20602 -2;20782 -2;24056 -1;24115 -1;25529 -1;25602 -1;30148 -2;30268 -2;34524 -1;34638 -1;25532 -1;25603 -1;30150 -2;30269 -2;34525 -1;34639 -1;35538 -1;35610 -1;36519 -2;36633 -2;36727 -1;36762 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08152 B09408.236;17420 B09408.178;17638 B09408.179;20602 B09408.180;20782 B09408.181;20602 B09408.182;20782 B09408.183;24056 B09408.184;24115 B09408.185;25529 B09408.186;25602 B09408.187;30148 B09408.188;30268 B09408.189;30148 B09408.190;30268 B09408.191;34524 B09408.192;34638 B09408.193;25532 B09408.194;25603 B09408.195;30150 B09408.196;30269 B09408.197;30150 B09408.198;30269 B09408.199;34525 B09408.200;34639 B09408.201;35538 B09408.202;35610 B09408.203;36519 B09408.204;36633 B09408.205;36519 B09408.206;36633 B09408.207;36727 B09408.208;36762 B09408.209"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-142585) 33554432, degreeTerms% "08147 1;08151 -1;17423 -1;17638 -1;20605 -2;20782 -2;24058 -1;24115 -1;25533 -1;25602 -1;30152 -2;30268 -2;34527 -1;34638 -1;25535 -1;25603 -1;30154 -2;30269 -2;34528 -1;34639 -1;35540 -1;35610 -1;36522 -2;36633 -2;36729 -1;36762 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08151 B09408.236;17423 B09408.241;17638 B09408.179;20605 B09408.212;20782 B09408.181;20605 B09408.242;20782 B09408.183;24058 B09408.214;24115 B09408.185;25533 B09408.229;25602 B09408.187;30152 B09408.216;30268 B09408.189;30152 B09408.231;30268 B09408.191;34527 B09408.218;34638 B09408.193;25535 B09408.243;25603 B09408.195;30154 B09408.220;30269 B09408.197;30154 B09408.244;30269 B09408.199;34528 B09408.222;34639 B09408.201;35540 B09408.233;35610 B09408.203;36522 B09408.224;36633 B09408.205;36522 B09408.235;36633 B09408.207;36729 B09408.226;36762 B09408.209"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-550055) 67108864, degreeTerms% "08147 1;08150 -1;20388 -1;20602 -1;20605 -1;20782 -1;23934 -1;24056 -1;24058 -1;24115 -1;29944 -1;30148 -1;30152 -1;30268 -1;34424 -1;34524 -1;34527 -1;34638 -1;29946 -1;30150 -1;30154 -1;30269 -1;34425 -1;34525 -1;34528 -1;34639 -1;36419 -1;36519 -1;36522 -1;36633 -1;36694 -1;36727 -1;36729 -1;36762 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08150 B09408.210;20388 B09408.211;20602 B09408.180;20605 B09408.212;20782 B09408.181;23934 B09408.213;24056 B09408.184;24058 B09408.214;24115 B09408.185;29944 B09408.215;30148 B09408.188;30152 B09408.216;30268 B09408.189;34424 B09408.217;34524 B09408.192;34527 B09408.218;34638 B09408.193;29946 B09408.219;30150 B09408.196;30154 B09408.220;30269 B09408.197;34425 B09408.221;34525 B09408.200;34528 B09408.222;34639 B09408.201;36419 B09408.223;36519 B09408.204;36522 B09408.224;36633 B09408.205;36694 B09408.225;36727 B09408.208;36729 B09408.226;36762 B09408.209"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09584
end
end
