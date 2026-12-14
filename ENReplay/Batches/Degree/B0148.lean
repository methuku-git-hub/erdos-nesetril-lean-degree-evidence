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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022

@[expose] public section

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
