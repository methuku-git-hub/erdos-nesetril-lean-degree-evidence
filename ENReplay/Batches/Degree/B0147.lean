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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-824123) 67108864, degreeTerms% "07955 1;07958 -1;20074 -1;20326 -1;20536 -1;20729 -1;23746 -1;23888 -1;23999 -1;24072 -1;29766 -1;29868 -1;30033 -1;30172 -1;33608 -1;33777 -1;34130 -1;34326 -1;29768 -1;29870 -1;30034 -1;30173 -1;33609 -1;33778 -1;34131 -1;34327 -1;36176 -1;36228 -1;36294 -1;36356 -1;36474 -1;36546 -1;36608 -1;36658 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07958 B09408.0;20074 B09408.1;20326 B09408.2;20536 B09408.3;20729 B09408.4;23746 B09408.5;23888 B09408.6;23999 B09408.7;24072 B09408.8;29766 B09408.9;29868 B09408.10;30033 B09408.11;30172 B09408.12;33608 B09408.13;33777 B09408.14;34130 B09408.15;34326 B09408.16;29768 B09408.17;29870 B09408.18;30034 B09408.19;30173 B09408.20;33609 B09408.21;33778 B09408.22;34131 B09408.23;34327 B09408.24;36176 B09408.25;36228 B09408.26;36294 B09408.27;36356 B09408.28;36474 B09408.29;36546 B09408.30;36608 B09408.31;36658 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-217811) 16777216, degreeTerms% "07955 1;07957 -1;24813 -1;25026 -1;25409 -1;25549 -1;27891 -1;28046 -1;29293 -1;29606 -1;29766 -1;29868 -1;30033 -1;30172 -1;33608 -1;33777 -1;34130 -1;34326 -1;35019 -1;35112 -1;35310 -1;35422 -1;35792 -1;35842 -1;36053 -1;36113 -1;36176 -1;36228 -1;36294 -1;36356 -1;36474 -1;36546 -1;36608 -1;36658 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07957 B09408.0;24813 B09408.33;25026 B09408.34;25409 B09408.35;25549 B09408.36;27891 B09408.37;28046 B09408.38;29293 B09408.39;29606 B09408.40;29766 B09408.9;29868 B09408.10;30033 B09408.11;30172 B09408.12;33608 B09408.13;33777 B09408.14;34130 B09408.15;34326 B09408.16;35019 B09408.41;35112 B09408.42;35310 B09408.43;35422 B09408.44;35792 B09408.45;35842 B09408.46;36053 B09408.47;36113 B09408.48;36176 B09408.25;36228 B09408.26;36294 B09408.27;36356 B09408.28;36474 B09408.29;36546 B09408.30;36608 B09408.31;36658 B09408.32"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-676315) 67108864, degreeTerms% "07955 1;07956 -1;24829 -1;25036 -1;25417 -1;25558 -1;27899 -1;28054 -1;29303 -1;29616 -1;29768 -1;29870 -1;30034 -1;30173 -1;33609 -1;33778 -1;34131 -1;34327 -1;35019 -1;35112 -1;35310 -1;35422 -1;35792 -1;35842 -1;36053 -1;36113 -1;36176 -1;36228 -1;36294 -1;36356 -1;36474 -1;36546 -1;36608 -1;36658 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07956 B09408.0;24829 B09408.49;25036 B09408.50;25417 B09408.51;25558 B09408.52;27899 B09408.53;28054 B09408.54;29303 B09408.55;29616 B09408.56;29768 B09408.17;29870 B09408.18;30034 B09408.19;30173 B09408.20;33609 B09408.21;33778 B09408.22;34131 B09408.23;34327 B09408.24;35019 B09408.41;35112 B09408.42;35310 B09408.43;35422 B09408.44;35792 B09408.45;35842 B09408.46;36053 B09408.47;36113 B09408.48;36176 B09408.25;36228 B09408.26;36294 B09408.27;36356 B09408.28;36474 B09408.29;36546 B09408.30;36608 B09408.31;36658 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (18245) 16777216, degreeTerms% "07962 1;07967 -1;17215 -1;17607 -1;19989 -1;20627 -1;20327 -1;20730 -1;23889 -1;24073 -1;25038 -2;25559 -2;28055 -2;29617 -2;29872 -2;30175 -2;33779 -2;34329 -2;35113 -1;35424 -1;35843 -1;36115 -1;36229 -1;36358 -1;36550 -1;36661 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07967 B09408.0;17215 B09408.57;17607 B09408.58;19989 B09408.59;20627 B09408.60;20327 B09408.2;20730 B09408.4;23889 B09408.6;24073 B09408.8;25038 B09408.34;25559 B09408.36;28055 B09408.61;29617 B09408.40;29872 B09408.10;30175 B09408.12;33779 B09408.14;34329 B09408.16;25038 B09408.50;25559 B09408.52;28055 B09408.54;29617 B09408.56;29872 B09408.18;30175 B09408.20;33779 B09408.22;34329 B09408.24;35113 B09408.42;35424 B09408.44;35843 B09408.46;36115 B09408.48;36229 B09408.26;36358 B09408.28;36550 B09408.30;36661 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1071225) 33554432, degreeTerms% "07962 1;07966 -1;17364 -1;17607 -1;20445 -1;20627 -1;20514 -1;20730 -1;23993 -1;24073 -1;25412 -2;25559 -2;29304 -2;29617 -2;30036 -2;30175 -2;34133 -2;34329 -2;35312 -1;35424 -1;36055 -1;36115 -1;36296 -1;36358 -1;36611 -1;36661 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07966 B09408.0;17364 B09408.62;17607 B09408.58;20445 B09408.63;20627 B09408.60;20514 B09408.3;20730 B09408.4;23993 B09408.64;24073 B09408.8;25412 B09408.65;25559 B09408.36;29304 B09408.39;29617 B09408.40;30036 B09408.11;30175 B09408.12;34133 B09408.15;34329 B09408.16;25412 B09408.66;25559 B09408.52;29304 B09408.55;29617 B09408.56;30036 B09408.19;30175 B09408.20;34133 B09408.23;34329 B09408.24;35312 B09408.43;35424 B09408.44;36055 B09408.47;36115 B09408.48;36296 B09408.27;36358 B09408.28;36611 B09408.31;36661 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7891) 67108864, degreeTerms% "07962 1;07965 -1;19479 -1;19989 -1;20445 -1;20627 -1;23747 -1;23889 -1;23993 -1;24073 -1;27907 -2;28055 -2;29304 -2;29617 -2;33610 -2;33779 -2;34133 -2;34329 -2;35793 -1;35843 -1;36055 -1;36115 -1;36478 -1;36550 -1;36611 -1;36661 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07965 B09408.0;19479 B09408.67;19989 B09408.59;20445 B09408.63;20627 B09408.60;23747 B09408.5;23889 B09408.6;23993 B09408.64;24073 B09408.8;27907 B09408.37;28055 B09408.61;29304 B09408.39;29617 B09408.40;33610 B09408.13;33779 B09408.14;34133 B09408.15;34329 B09408.16;27907 B09408.53;28055 B09408.54;29304 B09408.55;29617 B09408.56;33610 B09408.21;33779 B09408.22;34133 B09408.23;34329 B09408.24;35793 B09408.45;35843 B09408.46;36055 B09408.47;36115 B09408.48;36478 B09408.29;36550 B09408.30;36611 B09408.31;36661 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1840743) 67108864, degreeTerms% "07962 1;07964 -1;20075 -1;20327 -1;20514 -1;20730 -1;23747 -1;23889 -1;23993 -1;24073 -1;29770 -2;29872 -2;30036 -2;30175 -2;33610 -2;33779 -2;34133 -2;34329 -2;36177 -1;36229 -1;36296 -1;36358 -1;36478 -1;36550 -1;36611 -1;36661 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07964 B09408.0;20075 B09408.1;20327 B09408.2;20514 B09408.3;20730 B09408.4;23747 B09408.5;23889 B09408.6;23993 B09408.64;24073 B09408.8;29770 B09408.9;29872 B09408.10;30036 B09408.11;30175 B09408.12;33610 B09408.13;33779 B09408.14;34133 B09408.15;34329 B09408.16;29770 B09408.17;29872 B09408.18;30036 B09408.19;30175 B09408.20;33610 B09408.21;33779 B09408.22;34133 B09408.23;34329 B09408.24;36177 B09408.25;36229 B09408.26;36296 B09408.27;36358 B09408.28;36478 B09408.29;36550 B09408.30;36611 B09408.31;36661 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7293885) 67108864, degreeTerms% "07962 1;07963 -1;24831 -1;25038 -1;25412 -1;25559 -1;27907 -1;28055 -1;29304 -1;29617 -1;29770 -1;29872 -1;30036 -1;30175 -1;33610 -1;33779 -1;34133 -1;34329 -1;35020 -1;35113 -1;35312 -1;35424 -1;35793 -1;35843 -1;36055 -1;36115 -1;36177 -1;36229 -1;36296 -1;36358 -1;36478 -1;36550 -1;36611 -1;36661 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07963 B09408.68;24831 B09408.33;25038 B09408.34;25412 B09408.65;25559 B09408.36;27907 B09408.37;28055 B09408.61;29304 B09408.39;29617 B09408.40;29770 B09408.9;29872 B09408.10;30036 B09408.11;30175 B09408.12;33610 B09408.13;33779 B09408.14;34133 B09408.15;34329 B09408.16;35020 B09408.41;35113 B09408.42;35312 B09408.43;35424 B09408.44;35793 B09408.45;35843 B09408.46;36055 B09408.47;36115 B09408.48;36177 B09408.25;36229 B09408.26;36296 B09408.27;36358 B09408.28;36478 B09408.29;36550 B09408.30;36611 B09408.31;36661 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-7293885) 67108864, degreeTerms% "07962 1;07963 -1;24831 -1;25038 -1;25412 -1;25559 -1;27907 -1;28055 -1;29304 -1;29617 -1;29770 -1;29872 -1;30036 -1;30175 -1;33610 -1;33779 -1;34133 -1;34329 -1;35020 -1;35113 -1;35312 -1;35424 -1;35793 -1;35843 -1;36055 -1;36115 -1;36177 -1;36229 -1;36296 -1;36358 -1;36478 -1;36550 -1;36611 -1;36661 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-225587) 33554432, degreeTerms% "07968 1;07974 -1;17216 -1;17608 -1;19990 -1;20629 -1;20328 -1;20731 -1;23890 -1;24074 -1;25037 -1;25560 -1;28056 -1;29619 -1;29871 -1;30176 -1;33780 -1;34330 -1;25039 -1;25561 -1;28057 -1;29620 -1;29873 -1;30177 -1;33781 -1;34331 -1;35114 -1;35425 -1;35844 -1;36116 -1;36230 -1;36359 -1;36551 -1;36662 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07974 B09408.0;17216 B09408.57;17608 B09408.58;19990 B09408.59;20629 B09408.60;20328 B09408.2;20731 B09408.4;23890 B09408.6;24074 B09408.8;25037 B09408.34;25560 B09408.36;28056 B09408.61;29619 B09408.40;29871 B09408.10;30176 B09408.12;33780 B09408.14;34330 B09408.16;25039 B09408.50;25561 B09408.52;28057 B09408.54;29620 B09408.56;29873 B09408.18;30177 B09408.20;33781 B09408.22;34331 B09408.24;35114 B09408.42;35425 B09408.44;35844 B09408.46;36116 B09408.48;36230 B09408.26;36359 B09408.28;36551 B09408.30;36662 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-232091) 8388608, degreeTerms% "07968 1;07973 -1;17371 -1;17608 -1;20452 -1;20629 -1;20528 -1;20731 -1;24001 -1;24074 -1;25404 -1;25560 -1;29306 -1;29619 -1;30037 -1;30176 -1;34134 -1;34330 -1;25419 -1;25561 -1;29307 -1;29620 -1;30038 -1;30177 -1;34135 -1;34331 -1;35313 -1;35425 -1;36056 -1;36116 -1;36297 -1;36359 -1;36612 -1;36662 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07973 B09408.0;17371 B09408.62;17608 B09408.58;20452 B09408.69;20629 B09408.60;20528 B09408.3;20731 B09408.4;24001 B09408.7;24074 B09408.8;25404 B09408.65;25560 B09408.36;29306 B09408.39;29619 B09408.40;30037 B09408.11;30176 B09408.12;34134 B09408.15;34330 B09408.16;25419 B09408.51;25561 B09408.52;29307 B09408.55;29620 B09408.56;30038 B09408.19;30177 B09408.20;34135 B09408.23;34331 B09408.24;35313 B09408.43;35425 B09408.44;36056 B09408.47;36116 B09408.48;36297 B09408.27;36359 B09408.28;36612 B09408.31;36662 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-419025) 67108864, degreeTerms% "07968 1;07972 -1;19502 -1;19990 -1;20452 -1;20629 -1;23748 -1;23890 -1;24001 -1;24074 -1;27910 -1;28056 -1;29306 -1;29619 -1;33611 -1;33780 -1;34134 -1;34330 -1;27911 -1;28057 -1;29307 -1;29620 -1;33612 -1;33781 -1;34135 -1;34331 -1;35794 -1;35844 -1;36056 -1;36116 -1;36479 -1;36551 -1;36612 -1;36662 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07972 B09408.0;19502 B09408.67;19990 B09408.59;20452 B09408.69;20629 B09408.60;23748 B09408.5;23890 B09408.6;24001 B09408.7;24074 B09408.8;27910 B09408.37;28056 B09408.61;29306 B09408.39;29619 B09408.40;33611 B09408.13;33780 B09408.14;34134 B09408.15;34330 B09408.16;27911 B09408.53;28057 B09408.54;29307 B09408.55;29620 B09408.56;33612 B09408.21;33781 B09408.22;34135 B09408.23;34331 B09408.24;35794 B09408.45;35844 B09408.46;36056 B09408.47;36116 B09408.48;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-801807) 67108864, degreeTerms% "07968 1;07971 -1;20076 -1;20328 -1;20528 -1;20731 -1;23748 -1;23890 -1;24001 -1;24074 -1;29769 -1;29871 -1;30037 -1;30176 -1;33611 -1;33780 -1;34134 -1;34330 -1;29771 -1;29873 -1;30038 -1;30177 -1;33612 -1;33781 -1;34135 -1;34331 -1;36178 -1;36230 -1;36297 -1;36359 -1;36479 -1;36551 -1;36612 -1;36662 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07971 B09408.0;20076 B09408.1;20328 B09408.2;20528 B09408.3;20731 B09408.4;23748 B09408.5;23890 B09408.6;24001 B09408.7;24074 B09408.8;29769 B09408.9;29871 B09408.10;30037 B09408.11;30176 B09408.12;33611 B09408.13;33780 B09408.14;34134 B09408.15;34330 B09408.16;29771 B09408.17;29873 B09408.18;30038 B09408.19;30177 B09408.20;33612 B09408.21;33781 B09408.22;34135 B09408.23;34331 B09408.24;36178 B09408.25;36230 B09408.26;36297 B09408.27;36359 B09408.28;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1287291) 16777216, degreeTerms% "07968 1;07970 -1;24830 -1;25037 -1;25404 -1;25560 -1;27910 -1;28056 -1;29306 -1;29619 -1;29769 -1;29871 -1;30037 -1;30176 -1;33611 -1;33780 -1;34134 -1;34330 -1;35021 -1;35114 -1;35313 -1;35425 -1;35794 -1;35844 -1;36056 -1;36116 -1;36178 -1;36230 -1;36297 -1;36359 -1;36479 -1;36551 -1;36612 -1;36662 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07970 B09408.0;24830 B09408.33;25037 B09408.34;25404 B09408.65;25560 B09408.36;27910 B09408.37;28056 B09408.61;29306 B09408.39;29619 B09408.40;29769 B09408.9;29871 B09408.10;30037 B09408.11;30176 B09408.12;33611 B09408.13;33780 B09408.14;34134 B09408.15;34330 B09408.16;35021 B09408.41;35114 B09408.42;35313 B09408.43;35425 B09408.44;35794 B09408.45;35844 B09408.46;36056 B09408.47;36116 B09408.48;36178 B09408.25;36230 B09408.26;36297 B09408.27;36359 B09408.28;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1231073) 16777216, degreeTerms% "07968 1;07969 -1;24832 -1;25039 -1;25419 -1;25561 -1;27911 -1;28057 -1;29307 -1;29620 -1;29771 -1;29873 -1;30038 -1;30177 -1;33612 -1;33781 -1;34135 -1;34331 -1;35021 -1;35114 -1;35313 -1;35425 -1;35794 -1;35844 -1;36056 -1;36116 -1;36178 -1;36230 -1;36297 -1;36359 -1;36479 -1;36551 -1;36612 -1;36662 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07969 B09408.0;24832 B09408.49;25039 B09408.50;25419 B09408.51;25561 B09408.52;27911 B09408.53;28057 B09408.54;29307 B09408.55;29620 B09408.56;29771 B09408.17;29873 B09408.18;30038 B09408.19;30177 B09408.20;33612 B09408.21;33781 B09408.22;34135 B09408.23;34331 B09408.24;35021 B09408.41;35114 B09408.42;35313 B09408.43;35425 B09408.44;35794 B09408.45;35844 B09408.46;36056 B09408.47;36116 B09408.48;36178 B09408.25;36230 B09408.26;36297 B09408.27;36359 B09408.28;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1308699) 67108864, degreeTerms% "07975 1;07980 -1;17217 -1;17609 -1;19991 -1;20631 -1;20329 -1;20732 -1;23891 -1;24076 -1;25041 -2;25562 -2;28059 -2;29622 -2;29875 -2;30180 -2;33785 -2;34335 -2;35116 -1;35427 -1;35845 -1;36117 -1;36233 -1;36362 -1;36552 -1;36663 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07980 B09408.0;17217 B09408.57;17609 B09408.58;19991 B09408.59;20631 B09408.60;20329 B09408.2;20732 B09408.4;23891 B09408.6;24076 B09408.8;25041 B09408.34;25562 B09408.36;28059 B09408.61;29622 B09408.40;29875 B09408.10;30180 B09408.12;33785 B09408.14;34335 B09408.16;25041 B09408.50;25562 B09408.52;28059 B09408.54;29622 B09408.56;29875 B09408.18;30180 B09408.20;33785 B09408.22;34335 B09408.24;35116 B09408.42;35427 B09408.44;35845 B09408.46;36117 B09408.48;36233 B09408.26;36362 B09408.28;36552 B09408.30;36663 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-393647) 67108864, degreeTerms% "07975 1;07979 -1;17386 -1;17609 -1;20454 -1;20631 -1;20537 -1;20732 -1;24003 -1;24076 -1;25420 -2;25562 -2;29309 -2;29622 -2;30041 -2;30180 -2;34139 -2;34335 -2;35315 -1;35427 -1;36059 -1;36117 -1;36300 -1;36362 -1;36613 -1;36663 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07979 B09408.0;17386 B09408.62;17609 B09408.58;20454 B09408.69;20631 B09408.60;20537 B09408.3;20732 B09408.4;24003 B09408.7;24076 B09408.8;25420 B09408.35;25562 B09408.36;29309 B09408.39;29622 B09408.40;30041 B09408.11;30180 B09408.12;34139 B09408.15;34335 B09408.16;25420 B09408.51;25562 B09408.52;29309 B09408.55;29622 B09408.56;30041 B09408.19;30180 B09408.20;34139 B09408.23;34335 B09408.24;35315 B09408.43;35427 B09408.44;36059 B09408.47;36117 B09408.48;36300 B09408.27;36362 B09408.28;36613 B09408.31;36663 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1301917) 67108864, degreeTerms% "07975 1;07978 -1;19485 -1;19991 -1;20454 -1;20631 -1;23749 -1;23891 -1;24003 -1;24076 -1;27909 -2;28059 -2;29309 -2;29622 -2;33616 -2;33785 -2;34139 -2;34335 -2;35797 -1;35845 -1;36059 -1;36117 -1;36480 -1;36552 -1;36613 -1;36663 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07978 B09408.0;19485 B09408.67;19991 B09408.59;20454 B09408.69;20631 B09408.60;23749 B09408.5;23891 B09408.6;24003 B09408.7;24076 B09408.8;27909 B09408.37;28059 B09408.61;29309 B09408.39;29622 B09408.40;33616 B09408.13;33785 B09408.14;34139 B09408.15;34335 B09408.16;27909 B09408.53;28059 B09408.54;29309 B09408.55;29622 B09408.56;33616 B09408.21;33785 B09408.22;34139 B09408.23;34335 B09408.24;35797 B09408.45;35845 B09408.46;36059 B09408.47;36117 B09408.48;36480 B09408.29;36552 B09408.30;36613 B09408.31;36663 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1536325) 33554432, degreeTerms% "07975 1;07977 -1;20077 -1;20329 -1;20537 -1;20732 -1;23749 -1;23891 -1;24003 -1;24076 -1;29773 -2;29875 -2;30041 -2;30180 -2;33616 -2;33785 -2;34139 -2;34335 -2;36181 -1;36233 -1;36300 -1;36362 -1;36480 -1;36552 -1;36613 -1;36663 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07977 B09408.0;20077 B09408.1;20329 B09408.2;20537 B09408.3;20732 B09408.4;23749 B09408.5;23891 B09408.6;24003 B09408.7;24076 B09408.8;29773 B09408.9;29875 B09408.10;30041 B09408.11;30180 B09408.12;33616 B09408.13;33785 B09408.14;34139 B09408.15;34335 B09408.16;29773 B09408.17;29875 B09408.18;30041 B09408.19;30180 B09408.20;33616 B09408.21;33785 B09408.22;34139 B09408.23;34335 B09408.24;36181 B09408.25;36233 B09408.26;36300 B09408.27;36362 B09408.28;36480 B09408.29;36552 B09408.30;36613 B09408.31;36663 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-652037) 16777216, degreeTerms% "07975 1;07976 -1;24834 -1;25041 -1;25420 -1;25562 -1;27909 -1;28059 -1;29309 -1;29622 -1;29773 -1;29875 -1;30041 -1;30180 -1;33616 -1;33785 -1;34139 -1;34335 -1;35023 -1;35116 -1;35315 -1;35427 -1;35797 -1;35845 -1;36059 -1;36117 -1;36181 -1;36233 -1;36300 -1;36362 -1;36480 -1;36552 -1;36613 -1;36663 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07976 B09408.68;24834 B09408.33;25041 B09408.34;25420 B09408.35;25562 B09408.36;27909 B09408.37;28059 B09408.61;29309 B09408.39;29622 B09408.40;29773 B09408.9;29875 B09408.10;30041 B09408.11;30180 B09408.12;33616 B09408.13;33785 B09408.14;34139 B09408.15;34335 B09408.16;35023 B09408.41;35116 B09408.42;35315 B09408.43;35427 B09408.44;35797 B09408.45;35845 B09408.46;36059 B09408.47;36117 B09408.48;36181 B09408.25;36233 B09408.26;36300 B09408.27;36362 B09408.28;36480 B09408.29;36552 B09408.30;36613 B09408.31;36663 B09408.32"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-652037) 16777216, degreeTerms% "07975 1;07976 -1;24834 -1;25041 -1;25420 -1;25562 -1;27909 -1;28059 -1;29309 -1;29622 -1;29773 -1;29875 -1;30041 -1;30180 -1;33616 -1;33785 -1;34139 -1;34335 -1;35023 -1;35116 -1;35315 -1;35427 -1;35797 -1;35845 -1;36059 -1;36117 -1;36181 -1;36233 -1;36300 -1;36362 -1;36480 -1;36552 -1;36613 -1;36663 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-675239) 33554432, degreeTerms% "07981 1;07987 -1;17218 -1;17610 -1;19986 -1;20632 -1;20344 -1;20741 -1;23894 -1;24077 -1;25024 -1;25547 -1;28043 -1;29605 -1;29877 -1;30191 -1;33786 -1;34336 -1;25042 -1;25564 -1;28053 -1;29624 -1;29886 -1;30200 -1;33795 -1;34346 -1;35117 -1;35428 -1;35846 -1;36118 -1;36234 -1;36363 -1;36553 -1;36664 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07987 B09408.0;17218 B09408.57;17610 B09408.58;19986 B09408.70;20632 B09408.60;20344 B09408.2;20741 B09408.4;23894 B09408.6;24077 B09408.8;25024 B09408.34;25547 B09408.36;28043 B09408.38;29605 B09408.40;29877 B09408.10;30191 B09408.12;33786 B09408.14;34336 B09408.16;25042 B09408.71;25564 B09408.52;28053 B09408.72;29624 B09408.56;29886 B09408.18;30200 B09408.20;33795 B09408.22;34346 B09408.24;35117 B09408.42;35428 B09408.44;35846 B09408.46;36118 B09408.48;36234 B09408.26;36363 B09408.28;36553 B09408.30;36664 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1113005) 67108864, degreeTerms% "07981 1;07986 -1;17387 -1;17610 -1;20455 -1;20632 -1;20543 -1;20741 -1;24005 -1;24077 -1;25408 -1;25547 -1;29292 -1;29605 -1;30051 -1;30191 -1;34140 -1;34336 -1;25422 -1;25564 -1;29311 -1;29624 -1;30058 -1;30200 -1;34150 -1;34346 -1;35316 -1;35428 -1;36060 -1;36118 -1;36309 -1;36363 -1;36614 -1;36664 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07986 B09408.0;17387 B09408.62;17610 B09408.58;20455 B09408.69;20632 B09408.60;20543 B09408.3;20741 B09408.4;24005 B09408.7;24077 B09408.8;25408 B09408.35;25547 B09408.36;29292 B09408.39;29605 B09408.40;30051 B09408.11;30191 B09408.12;34140 B09408.15;34336 B09408.16;25422 B09408.51;25564 B09408.52;29311 B09408.55;29624 B09408.56;30058 B09408.19;30200 B09408.20;34150 B09408.23;34346 B09408.24;35316 B09408.43;35428 B09408.44;36060 B09408.47;36118 B09408.48;36309 B09408.27;36363 B09408.28;36614 B09408.31;36664 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2468017) 67108864, degreeTerms% "07981 1;07985 -1;19496 -1;19986 -1;20455 -1;20632 -1;23752 -1;23894 -1;24005 -1;24077 -1;27889 -1;28043 -1;29292 -1;29605 -1;33617 -1;33786 -1;34140 -1;34336 -1;27898 -1;28053 -1;29311 -1;29624 -1;33626 -1;33795 -1;34150 -1;34346 -1;35798 -1;35846 -1;36060 -1;36118 -1;36481 -1;36553 -1;36614 -1;36664 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07985 B09408.0;19496 B09408.67;19986 B09408.70;20455 B09408.69;20632 B09408.60;23752 B09408.5;23894 B09408.6;24005 B09408.7;24077 B09408.8;27889 B09408.37;28043 B09408.38;29292 B09408.39;29605 B09408.40;33617 B09408.13;33786 B09408.14;34140 B09408.15;34336 B09408.16;27898 B09408.53;28053 B09408.72;29311 B09408.55;29624 B09408.56;33626 B09408.21;33795 B09408.22;34150 B09408.23;34346 B09408.24;35798 B09408.45;35846 B09408.46;36060 B09408.47;36118 B09408.48;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1380465) 67108864, degreeTerms% "07981 1;07984 -1;20085 -1;20344 -1;20543 -1;20741 -1;23752 -1;23894 -1;24005 -1;24077 -1;29775 -1;29877 -1;30051 -1;30191 -1;33617 -1;33786 -1;34140 -1;34336 -1;29792 -1;29886 -1;30058 -1;30200 -1;33626 -1;33795 -1;34150 -1;34346 -1;36189 -1;36234 -1;36309 -1;36363 -1;36481 -1;36553 -1;36614 -1;36664 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07984 B09408.0;20085 B09408.1;20344 B09408.2;20543 B09408.3;20741 B09408.4;23752 B09408.5;23894 B09408.6;24005 B09408.7;24077 B09408.8;29775 B09408.9;29877 B09408.10;30051 B09408.11;30191 B09408.12;33617 B09408.13;33786 B09408.14;34140 B09408.15;34336 B09408.16;29792 B09408.17;29886 B09408.18;30058 B09408.19;30200 B09408.20;33626 B09408.21;33795 B09408.22;34150 B09408.23;34346 B09408.24;36189 B09408.25;36234 B09408.26;36309 B09408.27;36363 B09408.28;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1383739) 67108864, degreeTerms% "07981 1;07983 -1;24811 -1;25024 -1;25408 -1;25547 -1;27889 -1;28043 -1;29292 -1;29605 -1;29775 -1;29877 -1;30051 -1;30191 -1;33617 -1;33786 -1;34140 -1;34336 -1;35024 -1;35117 -1;35316 -1;35428 -1;35798 -1;35846 -1;36060 -1;36118 -1;36189 -1;36234 -1;36309 -1;36363 -1;36481 -1;36553 -1;36614 -1;36664 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07983 B09408.0;24811 B09408.33;25024 B09408.34;25408 B09408.35;25547 B09408.36;27889 B09408.37;28043 B09408.38;29292 B09408.39;29605 B09408.40;29775 B09408.9;29877 B09408.10;30051 B09408.11;30191 B09408.12;33617 B09408.13;33786 B09408.14;34140 B09408.15;34336 B09408.16;35024 B09408.41;35117 B09408.42;35316 B09408.43;35428 B09408.44;35798 B09408.45;35846 B09408.46;36060 B09408.47;36118 B09408.48;36189 B09408.25;36234 B09408.26;36309 B09408.27;36363 B09408.28;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-873729) 33554432, degreeTerms% "07981 1;07982 -1;24835 -1;25042 -1;25422 -1;25564 -1;27898 -1;28053 -1;29311 -1;29624 -1;29792 -1;29886 -1;30058 -1;30200 -1;33626 -1;33795 -1;34150 -1;34346 -1;35024 -1;35117 -1;35316 -1;35428 -1;35798 -1;35846 -1;36060 -1;36118 -1;36189 -1;36234 -1;36309 -1;36363 -1;36481 -1;36553 -1;36614 -1;36664 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07982 B09408.0;24835 B09408.49;25042 B09408.71;25422 B09408.51;25564 B09408.52;27898 B09408.53;28053 B09408.72;29311 B09408.55;29624 B09408.56;29792 B09408.17;29886 B09408.18;30058 B09408.19;30200 B09408.20;33626 B09408.21;33795 B09408.22;34150 B09408.23;34346 B09408.24;35024 B09408.41;35117 B09408.42;35316 B09408.43;35428 B09408.44;35798 B09408.45;35846 B09408.46;36060 B09408.47;36118 B09408.48;36189 B09408.25;36234 B09408.26;36309 B09408.27;36363 B09408.28;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-541617) 33554432, degreeTerms% "07988 1;07993 -1;17219 -1;17611 -1;19987 -1;20633 -1;20345 -1;20742 -1;23895 -1;24078 -1;25028 -2;25550 -2;28045 -2;29607 -2;29879 -2;30192 -2;33787 -2;34337 -2;35118 -1;35429 -1;35847 -1;36119 -1;36235 -1;36364 -1;36554 -1;36665 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07993 B09408.0;17219 B09408.57;17611 B09408.58;19987 B09408.70;20633 B09408.60;20345 B09408.2;20742 B09408.4;23895 B09408.6;24078 B09408.8;25028 B09408.34;25550 B09408.36;28045 B09408.38;29607 B09408.40;29879 B09408.10;30192 B09408.12;33787 B09408.14;34337 B09408.16;25028 B09408.50;25550 B09408.52;28045 B09408.72;29607 B09408.56;29879 B09408.18;30192 B09408.20;33787 B09408.22;34337 B09408.24;35118 B09408.42;35429 B09408.44;35847 B09408.46;36119 B09408.48;36235 B09408.26;36364 B09408.28;36554 B09408.30;36665 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-546877) 33554432, degreeTerms% "07988 1;07992 -1;17388 -1;17611 -1;20456 -1;20633 -1;20544 -1;20742 -1;24006 -1;24078 -1;25410 -2;25550 -2;29294 -2;29607 -2;30052 -2;30192 -2;34141 -2;34337 -2;35317 -1;35429 -1;36061 -1;36119 -1;36310 -1;36364 -1;36615 -1;36665 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07992 B09408.0;17388 B09408.62;17611 B09408.58;20456 B09408.69;20633 B09408.60;20544 B09408.3;20742 B09408.4;24006 B09408.7;24078 B09408.8;25410 B09408.35;25550 B09408.36;29294 B09408.39;29607 B09408.40;30052 B09408.11;30192 B09408.12;34141 B09408.15;34337 B09408.16;25410 B09408.51;25550 B09408.52;29294 B09408.55;29607 B09408.56;30052 B09408.19;30192 B09408.20;34141 B09408.23;34337 B09408.24;35317 B09408.43;35429 B09408.44;36061 B09408.47;36119 B09408.48;36310 B09408.27;36364 B09408.28;36615 B09408.31;36665 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1320449) 67108864, degreeTerms% "07988 1;07991 -1;19497 -1;19987 -1;20456 -1;20633 -1;23753 -1;23895 -1;24006 -1;24078 -1;27890 -2;28045 -2;29294 -2;29607 -2;33618 -2;33787 -2;34141 -2;34337 -2;35799 -1;35847 -1;36061 -1;36119 -1;36482 -1;36554 -1;36615 -1;36665 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07991 B09408.0;19497 B09408.67;19987 B09408.70;20456 B09408.69;20633 B09408.60;23753 B09408.5;23895 B09408.6;24006 B09408.7;24078 B09408.8;27890 B09408.37;28045 B09408.38;29294 B09408.39;29607 B09408.40;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;27890 B09408.53;28045 B09408.72;29294 B09408.55;29607 B09408.56;33618 B09408.21;33787 B09408.22;34141 B09408.23;34337 B09408.24;35799 B09408.45;35847 B09408.46;36061 B09408.47;36119 B09408.48;36482 B09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-924575) 33554432, degreeTerms% "07988 1;07990 -1;20086 -1;20345 -1;20544 -1;20742 -1;23753 -1;23895 -1;24006 -1;24078 -1;29777 -2;29879 -2;30052 -2;30192 -2;33618 -2;33787 -2;34141 -2;34337 -2;36190 -1;36235 -1;36310 -1;36364 -1;36482 -1;36554 -1;36615 -1;36665 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07990 B09408.0;20086 B09408.1;20345 B09408.2;20544 B09408.3;20742 B09408.4;23753 B09408.5;23895 B09408.6;24006 B09408.7;24078 B09408.8;29777 B09408.9;29879 B09408.10;30052 B09408.11;30192 B09408.12;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;29777 B09408.17;29879 B09408.18;30052 B09408.19;30192 B09408.20;33618 B09408.21;33787 B09408.22;34141 B09408.23;34337 B09408.24;36190 B09408.25;36235 B09408.26;36310 B09408.27;36364 B09408.28;36482 B09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-287505) 16777216, degreeTerms% "07988 1;07989 -1;24814 -1;25028 -1;25410 -1;25550 -1;27890 -1;28045 -1;29294 -1;29607 -1;29777 -1;29879 -1;30052 -1;30192 -1;33618 -1;33787 -1;34141 -1;34337 -1;35025 -1;35118 -1;35317 -1;35429 -1;35799 -1;35847 -1;36061 -1;36119 -1;36190 -1;36235 -1;36310 -1;36364 -1;36482 -1;36554 -1;36615 -1;36665 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07989 B09408.68;24814 B09408.33;25028 B09408.34;25410 B09408.35;25550 B09408.36;27890 B09408.37;28045 B09408.38;29294 B09408.39;29607 B09408.40;29777 B09408.9;29879 B09408.10;30052 B09408.11;30192 B09408.12;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;35025 B09408.41;35118 B09408.42;35317 B09408.43;35429 B09408.44;35799 B09408.45;35847 B09408.46;36061 B09408.47;36119 B09408.48;36190 B09408.25;36235 B09408.26;36310 B09408.27;36364 B09408.28;36482 B09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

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

end EN.Certificate.ReplayDegreeRows.Rows09424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-287505) 16777216, degreeTerms% "07988 1;07989 -1;24814 -1;25028 -1;25410 -1;25550 -1;27890 -1;28045 -1;29294 -1;29607 -1;29777 -1;29879 -1;30052 -1;30192 -1;33618 -1;33787 -1;34141 -1;34337 -1;35025 -1;35118 -1;35317 -1;35429 -1;35799 -1;35847 -1;36061 -1;36119 -1;36190 -1;36235 -1;36310 -1;36364 -1;36482 -1;36554 -1;36615 -1;36665 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07989 B09408.68;24814 B09408.33;25028 B09408.34;25410 B09408.35;25550 B09408.36;27890 B09408.37;28045 B09408.38;29294 B09408.39;29607 B09408.40;29777 B09408.9;29879 B09408.10;30052 B09408.11;30192 B09408.12;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;35025 B09408.41;35118 B09408.42;35317 B09408.43;35429 B09408.44;35799 B09408.45;35847 B09408.46;36061 B09408.47;36119 B09408.48;36190 B09408.25;36235 B09408.26;36310 B09408.27;36364 B09408.28;36482 B09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1064181) 67108864, degreeTerms% "07994 1;08000 -1;17221 -1;17612 -1;19989 -1;20634 -1;20346 -1;20743 -1;23896 -1;24079 -1;25030 -1;25551 -1;28047 -1;29608 -1;29881 -1;30194 -1;33788 -1;34339 -1;25043 -1;25565 -1;28055 -1;29625 -1;29887 -1;30202 -1;33796 -1;34348 -1;35119 -1;35431 -1;35848 -1;36121 -1;36236 -1;36366 -1;36559 -1;36668 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08000 B09408.0;17221 B09408.57;17612 B09408.58;19989 B09408.70;20634 B09408.60;20346 B09408.2;20743 B09408.4;23896 B09408.6;24079 B09408.8;25030 B09408.34;25551 B09408.36;28047 B09408.38;29608 B09408.40;29881 B09408.10;30194 B09408.12;33788 B09408.14;34339 B09408.16;25043 B09408.71;25565 B09408.52;28055 B09408.72;29625 B09408.56;29887 B09408.73;30202 B09408.20;33796 B09408.22;34348 B09408.24;35119 B09408.42;35431 B09408.44;35848 B09408.46;36121 B09408.48;36236 B09408.26;36366 B09408.28;36559 B09408.30;36668 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1668631) 67108864, degreeTerms% "07994 1;07999 -1;17365 -1;17612 -1;20446 -1;20634 -1;20516 -1;20743 -1;23994 -1;24079 -1;25411 -1;25551 -1;29295 -1;29608 -1;30053 -1;30194 -1;34143 -1;34339 -1;25413 -1;25565 -1;29312 -1;29625 -1;30054 -1;30202 -1;34152 -1;34348 -1;35319 -1;35431 -1;36063 -1;36121 -1;36312 -1;36366 -1;36618 -1;36668 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07999 B09408.0;17365 B09408.62;17612 B09408.58;20446 B09408.63;20634 B09408.60;20516 B09408.3;20743 B09408.4;23994 B09408.64;24079 B09408.8;25411 B09408.35;25551 B09408.36;29295 B09408.39;29608 B09408.40;30053 B09408.11;30194 B09408.12;34143 B09408.15;34339 B09408.16;25413 B09408.66;25565 B09408.52;29312 B09408.55;29625 B09408.56;30054 B09408.74;30202 B09408.20;34152 B09408.23;34348 B09408.24;35319 B09408.43;35431 B09408.44;36063 B09408.47;36121 B09408.48;36312 B09408.27;36366 B09408.28;36618 B09408.31;36668 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-234087) 33554432, degreeTerms% "07994 1;07998 -1;19478 -1;19989 -1;20446 -1;20634 -1;23754 -1;23896 -1;23994 -1;24079 -1;27892 -1;28047 -1;29295 -1;29608 -1;33619 -1;33788 -1;34143 -1;34339 -1;27900 -1;28055 -1;29312 -1;29625 -1;33627 -1;33796 -1;34152 -1;34348 -1;35800 -1;35848 -1;36063 -1;36121 -1;36487 -1;36559 -1;36618 -1;36668 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07998 B09408.0;19478 B09408.67;19989 B09408.70;20446 B09408.63;20634 B09408.60;23754 B09408.5;23896 B09408.6;23994 B09408.64;24079 B09408.8;27892 B09408.37;28047 B09408.38;29295 B09408.39;29608 B09408.40;33619 B09408.13;33788 B09408.14;34143 B09408.15;34339 B09408.16;27900 B09408.53;28055 B09408.72;29312 B09408.55;29625 B09408.56;33627 B09408.21;33796 B09408.22;34152 B09408.23;34348 B09408.24;35800 B09408.45;35848 B09408.46;36063 B09408.47;36121 B09408.48;36487 B09408.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1662537) 16777216, degreeTerms% "07994 1;07997 -1;20087 -1;20346 -1;20516 -1;20743 -1;23754 -1;23896 -1;23994 -1;24079 -1;29779 -1;29881 -1;30053 -1;30194 -1;33619 -1;33788 -1;34143 -1;34339 -1;29794 -1;29887 -1;30054 -1;30202 -1;33627 -1;33796 -1;34152 -1;34348 -1;36191 -1;36236 -1;36312 -1;36366 -1;36487 -1;36559 -1;36618 -1;36668 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07997 B09408.0;20087 B09408.1;20346 B09408.2;20516 B09408.3;20743 B09408.4;23754 B09408.5;23896 B09408.6;23994 B09408.64;24079 B09408.8;29779 B09408.9;29881 B09408.10;30053 B09408.11;30194 B09408.12;33619 B09408.13;33788 B09408.14;34143 B09408.15;34339 B09408.16;29794 B09408.17;29887 B09408.73;30054 B09408.74;30202 B09408.20;33627 B09408.21;33796 B09408.22;34152 B09408.23;34348 B09408.24;36191 B09408.25;36236 B09408.26;36312 B09408.27;36366 B09408.28;36487 B09408.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5742121) 67108864, degreeTerms% "07994 1;07996 -1;24816 -1;25030 -1;25411 -1;25551 -1;27892 -1;28047 -1;29295 -1;29608 -1;29779 -1;29881 -1;30053 -1;30194 -1;33619 -1;33788 -1;34143 -1;34339 -1;35026 -1;35119 -1;35319 -1;35431 -1;35800 -1;35848 -1;36063 -1;36121 -1;36191 -1;36236 -1;36312 -1;36366 -1;36487 -1;36559 -1;36618 -1;36668 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07996 B09408.0;24816 B09408.33;25030 B09408.34;25411 B09408.35;25551 B09408.36;27892 B09408.37;28047 B09408.38;29295 B09408.39;29608 B09408.40;29779 B09408.9;29881 B09408.10;30053 B09408.11;30194 B09408.12;33619 B09408.13;33788 B09408.14;34143 B09408.15;34339 B09408.16;35026 B09408.41;35119 B09408.42;35319 B09408.43;35431 B09408.44;35800 B09408.45;35848 B09408.46;36063 B09408.47;36121 B09408.48;36191 B09408.25;36236 B09408.26;36312 B09408.27;36366 B09408.28;36487 B09408.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-854535) 8388608, degreeTerms% "07994 1;07995 -1;24837 -1;25043 -1;25413 -1;25565 -1;27900 -1;28055 -1;29312 -1;29625 -1;29794 -1;29887 -1;30054 -1;30202 -1;33627 -1;33796 -1;34152 -1;34348 -1;35026 -1;35119 -1;35319 -1;35431 -1;35800 -1;35848 -1;36063 -1;36121 -1;36191 -1;36236 -1;36312 -1;36366 -1;36487 -1;36559 -1;36618 -1;36668 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07995 B09408.0;24837 B09408.49;25043 B09408.71;25413 B09408.66;25565 B09408.52;27900 B09408.53;28055 B09408.72;29312 B09408.55;29625 B09408.56;29794 B09408.17;29887 B09408.73;30054 B09408.74;30202 B09408.20;33627 B09408.21;33796 B09408.22;34152 B09408.23;34348 B09408.24;35026 B09408.41;35119 B09408.42;35319 B09408.43;35431 B09408.44;35800 B09408.45;35848 B09408.46;36063 B09408.47;36121 B09408.48;36191 B09408.25;36236 B09408.26;36312 B09408.27;36366 B09408.28;36487 B09408.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-348715) 16777216, degreeTerms% "08001 1;08007 -1;17222 -1;17613 -1;19991 -1;20636 -1;20347 -1;20744 -1;23897 -1;24080 -1;25029 -1;25552 -1;28050 -1;29610 -1;29880 -1;30195 -1;33789 -1;34340 -1;25044 -1;25567 -1;28059 -1;29628 -1;29888 -1;30204 -1;33798 -1;34350 -1;35120 -1;35432 -1;35849 -1;36122 -1;36237 -1;36367 -1;36560 -1;36669 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08007 B09408.0;17222 B09408.57;17613 B09408.58;19991 B09408.70;20636 B09408.60;20347 B09408.2;20744 B09408.4;23897 B09408.6;24080 B09408.8;25029 B09408.34;25552 B09408.36;28050 B09408.38;29610 B09408.40;29880 B09408.10;30195 B09408.12;33789 B09408.14;34340 B09408.16;25044 B09408.71;25567 B09408.52;28059 B09408.72;29628 B09408.56;29888 B09408.18;30204 B09408.20;33798 B09408.22;34350 B09408.24;35120 B09408.42;35432 B09408.44;35849 B09408.46;36122 B09408.48;36237 B09408.26;36367 B09408.28;36560 B09408.30;36669 B09408.32"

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
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3044269) 67108864, degreeTerms% "08001 1;08006 -1;17372 -1;17613 -1;20457 -1;20636 -1;20530 -1;20744 -1;24007 -1;24080 -1;25402 -1;25552 -1;29297 -1;29610 -1;30045 -1;30195 -1;34144 -1;34340 -1;25423 -1;25567 -1;29315 -1;29628 -1;30059 -1;30204 -1;34154 -1;34350 -1;35320 -1;35432 -1;36064 -1;36122 -1;36313 -1;36367 -1;36619 -1;36669 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08006 B09408.0;17372 B09408.62;17613 B09408.58;20457 B09408.69;20636 B09408.60;20530 B09408.3;20744 B09408.4;24007 B09408.7;24080 B09408.8;25402 B09408.65;25552 B09408.36;29297 B09408.39;29610 B09408.40;30045 B09408.75;30195 B09408.12;34144 B09408.15;34340 B09408.16;25423 B09408.51;25567 B09408.52;29315 B09408.55;29628 B09408.56;30059 B09408.19;30204 B09408.20;34154 B09408.23;34350 B09408.24;35320 B09408.43;35432 B09408.44;36064 B09408.47;36122 B09408.48;36313 B09408.27;36367 B09408.28;36619 B09408.31;36669 B09408.32"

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
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2072067) 33554432, degreeTerms% "08001 1;08005 -1;19499 -1;19991 -1;20457 -1;20636 -1;23755 -1;23897 -1;24007 -1;24080 -1;27895 -1;28050 -1;29297 -1;29610 -1;33620 -1;33789 -1;34144 -1;34340 -1;27904 -1;28059 -1;29315 -1;29628 -1;33629 -1;33798 -1;34154 -1;34350 -1;35801 -1;35849 -1;36064 -1;36122 -1;36488 -1;36560 -1;36619 -1;36669 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08005 B09408.0;19499 B09408.67;19991 B09408.70;20457 B09408.69;20636 B09408.60;23755 B09408.5;23897 B09408.6;24007 B09408.7;24080 B09408.8;27895 B09408.37;28050 B09408.38;29297 B09408.39;29610 B09408.40;33620 B09408.13;33789 B09408.14;34144 B09408.15;34340 B09408.16;27904 B09408.53;28059 B09408.72;29315 B09408.55;29628 B09408.56;33629 B09408.21;33798 B09408.22;34154 B09408.23;34350 B09408.24;35801 B09408.45;35849 B09408.46;36064 B09408.47;36122 B09408.48;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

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
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2751327) 33554432, degreeTerms% "08001 1;08004 -1;20088 -1;20347 -1;20530 -1;20744 -1;23755 -1;23897 -1;24007 -1;24080 -1;29778 -1;29880 -1;30045 -1;30195 -1;33620 -1;33789 -1;34144 -1;34340 -1;29795 -1;29888 -1;30059 -1;30204 -1;33629 -1;33798 -1;34154 -1;34350 -1;36192 -1;36237 -1;36313 -1;36367 -1;36488 -1;36560 -1;36619 -1;36669 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08004 B09408.0;20088 B09408.1;20347 B09408.2;20530 B09408.3;20744 B09408.4;23755 B09408.5;23897 B09408.6;24007 B09408.7;24080 B09408.8;29778 B09408.9;29880 B09408.10;30045 B09408.75;30195 B09408.12;33620 B09408.13;33789 B09408.14;34144 B09408.15;34340 B09408.16;29795 B09408.17;29888 B09408.18;30059 B09408.19;30204 B09408.20;33629 B09408.21;33798 B09408.22;34154 B09408.23;34350 B09408.24;36192 B09408.25;36237 B09408.26;36313 B09408.27;36367 B09408.28;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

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
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-437873) 8388608, degreeTerms% "08001 1;08003 -1;24815 -1;25029 -1;25402 -1;25552 -1;27895 -1;28050 -1;29297 -1;29610 -1;29778 -1;29880 -1;30045 -1;30195 -1;33620 -1;33789 -1;34144 -1;34340 -1;35027 -1;35120 -1;35320 -1;35432 -1;35801 -1;35849 -1;36064 -1;36122 -1;36192 -1;36237 -1;36313 -1;36367 -1;36488 -1;36560 -1;36619 -1;36669 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08003 B09408.0;24815 B09408.33;25029 B09408.34;25402 B09408.65;25552 B09408.36;27895 B09408.37;28050 B09408.38;29297 B09408.39;29610 B09408.40;29778 B09408.9;29880 B09408.10;30045 B09408.75;30195 B09408.12;33620 B09408.13;33789 B09408.14;34144 B09408.15;34340 B09408.16;35027 B09408.41;35120 B09408.42;35320 B09408.43;35432 B09408.44;35801 B09408.45;35849 B09408.46;36064 B09408.47;36122 B09408.48;36192 B09408.25;36237 B09408.26;36313 B09408.27;36367 B09408.28;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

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
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4174295) 67108864, degreeTerms% "08001 1;08002 -1;24838 -1;25044 -1;25423 -1;25567 -1;27904 -1;28059 -1;29315 -1;29628 -1;29795 -1;29888 -1;30059 -1;30204 -1;33629 -1;33798 -1;34154 -1;34350 -1;35027 -1;35120 -1;35320 -1;35432 -1;35801 -1;35849 -1;36064 -1;36122 -1;36192 -1;36237 -1;36313 -1;36367 -1;36488 -1;36560 -1;36619 -1;36669 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08002 B09408.0;24838 B09408.49;25044 B09408.71;25423 B09408.51;25567 B09408.52;27904 B09408.53;28059 B09408.72;29315 B09408.55;29628 B09408.56;29795 B09408.17;29888 B09408.18;30059 B09408.19;30204 B09408.20;33629 B09408.21;33798 B09408.22;34154 B09408.23;34350 B09408.24;35027 B09408.41;35120 B09408.42;35320 B09408.43;35432 B09408.44;35801 B09408.45;35849 B09408.46;36064 B09408.47;36122 B09408.48;36192 B09408.25;36237 B09408.26;36313 B09408.27;36367 B09408.28;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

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
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1140875) 67108864, degreeTerms% "08008 1;08014 -1;17223 -1;17614 -1;19992 -1;20637 -1;20348 -1;20745 -1;23898 -1;24081 -1;25031 -1;25554 -1;28051 -1;29611 -1;29882 -1;30196 -1;33790 -1;34341 -1;25043 -1;25566 -1;28058 -1;29627 -1;29887 -1;30203 -1;33797 -1;34349 -1;35121 -1;35433 -1;35850 -1;36123 -1;36238 -1;36368 -1;36561 -1;36670 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08014 B09408.0;17223 B09408.57;17614 B09408.58;19992 B09408.70;20637 B09408.60;20348 B09408.2;20745 B09408.4;23898 B09408.6;24081 B09408.8;25031 B09408.34;25554 B09408.36;28051 B09408.38;29611 B09408.40;29882 B09408.10;30196 B09408.12;33790 B09408.14;34341 B09408.16;25043 B09408.50;25566 B09408.52;28058 B09408.72;29627 B09408.56;29887 B09408.18;30203 B09408.20;33797 B09408.22;34349 B09408.24;35121 B09408.42;35433 B09408.44;35850 B09408.46;36123 B09408.48;36238 B09408.26;36368 B09408.28;36561 B09408.30;36670 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-833707) 33554432, degreeTerms% "08008 1;08013 -1;17373 -1;17614 -1;20458 -1;20637 -1;20531 -1;20745 -1;24008 -1;24081 -1;25413 -1;25554 -1;29298 -1;29611 -1;30054 -1;30196 -1;34145 -1;34341 -1;25405 -1;25566 -1;29314 -1;29627 -1;30047 -1;30203 -1;34153 -1;34349 -1;35321 -1;35433 -1;36065 -1;36123 -1;36314 -1;36368 -1;36620 -1;36670 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08013 B09408.0;17373 B09408.76;17614 B09408.58;20458 B09408.69;20637 B09408.60;20531 B09408.77;20745 B09408.4;24008 B09408.7;24081 B09408.8;25413 B09408.35;25554 B09408.36;29298 B09408.39;29611 B09408.40;30054 B09408.11;30196 B09408.12;34145 B09408.15;34341 B09408.16;25405 B09408.66;25566 B09408.52;29314 B09408.55;29627 B09408.56;30047 B09408.74;30203 B09408.20;34153 B09408.23;34349 B09408.24;35321 B09408.43;35433 B09408.44;36065 B09408.47;36123 B09408.48;36314 B09408.27;36368 B09408.28;36620 B09408.31;36670 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1157779) 33554432, degreeTerms% "08008 1;08012 -1;19500 -1;19992 -1;20458 -1;20637 -1;23756 -1;23898 -1;24008 -1;24081 -1;27896 -1;28051 -1;29298 -1;29611 -1;33621 -1;33790 -1;34145 -1;34341 -1;27903 -1;28058 -1;29314 -1;29627 -1;33628 -1;33797 -1;34153 -1;34349 -1;35802 -1;35850 -1;36065 -1;36123 -1;36489 -1;36561 -1;36620 -1;36670 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08012 B09408.0;19500 B09408.67;19992 B09408.70;20458 B09408.69;20637 B09408.60;23756 B09408.5;23898 B09408.6;24008 B09408.7;24081 B09408.8;27896 B09408.37;28051 B09408.38;29298 B09408.39;29611 B09408.40;33621 B09408.13;33790 B09408.14;34145 B09408.15;34341 B09408.16;27903 B09408.53;28058 B09408.72;29314 B09408.55;29627 B09408.56;33628 B09408.21;33797 B09408.22;34153 B09408.23;34349 B09408.24;35802 B09408.45;35850 B09408.46;36065 B09408.47;36123 B09408.48;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1904213) 33554432, degreeTerms% "08008 1;08011 -1;20089 -1;20348 -1;20531 -1;20745 -1;23756 -1;23898 -1;24008 -1;24081 -1;29780 -1;29882 -1;30054 -1;30196 -1;33621 -1;33790 -1;34145 -1;34341 -1;29793 -1;29887 -1;30047 -1;30203 -1;33628 -1;33797 -1;34153 -1;34349 -1;36193 -1;36238 -1;36314 -1;36368 -1;36489 -1;36561 -1;36620 -1;36670 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08011 B09408.0;20089 B09408.1;20348 B09408.2;20531 B09408.77;20745 B09408.4;23756 B09408.5;23898 B09408.6;24008 B09408.7;24081 B09408.8;29780 B09408.9;29882 B09408.10;30054 B09408.11;30196 B09408.12;33621 B09408.13;33790 B09408.14;34145 B09408.15;34341 B09408.16;29793 B09408.17;29887 B09408.18;30047 B09408.74;30203 B09408.20;33628 B09408.21;33797 B09408.22;34153 B09408.23;34349 B09408.24;36193 B09408.25;36238 B09408.26;36314 B09408.27;36368 B09408.28;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-115723) 4194304, degreeTerms% "08008 1;08010 -1;24817 -1;25031 -1;25413 -1;25554 -1;27896 -1;28051 -1;29298 -1;29611 -1;29780 -1;29882 -1;30054 -1;30196 -1;33621 -1;33790 -1;34145 -1;34341 -1;35028 -1;35121 -1;35321 -1;35433 -1;35802 -1;35850 -1;36065 -1;36123 -1;36193 -1;36238 -1;36314 -1;36368 -1;36489 -1;36561 -1;36620 -1;36670 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08010 B09408.0;24817 B09408.33;25031 B09408.34;25413 B09408.35;25554 B09408.36;27896 B09408.37;28051 B09408.38;29298 B09408.39;29611 B09408.40;29780 B09408.9;29882 B09408.10;30054 B09408.11;30196 B09408.12;33621 B09408.13;33790 B09408.14;34145 B09408.15;34341 B09408.16;35028 B09408.41;35121 B09408.42;35321 B09408.43;35433 B09408.44;35802 B09408.45;35850 B09408.46;36065 B09408.47;36123 B09408.48;36193 B09408.25;36238 B09408.26;36314 B09408.27;36368 B09408.28;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-266259) 4194304, degreeTerms% "08008 1;08009 -1;24836 -1;25043 -1;25405 -1;25566 -1;27903 -1;28058 -1;29314 -1;29627 -1;29793 -1;29887 -1;30047 -1;30203 -1;33628 -1;33797 -1;34153 -1;34349 -1;35028 -1;35121 -1;35321 -1;35433 -1;35802 -1;35850 -1;36065 -1;36123 -1;36193 -1;36238 -1;36314 -1;36368 -1;36489 -1;36561 -1;36620 -1;36670 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08009 B09408.0;24836 B09408.49;25043 B09408.50;25405 B09408.66;25566 B09408.52;27903 B09408.53;28058 B09408.72;29314 B09408.55;29627 B09408.56;29793 B09408.17;29887 B09408.18;30047 B09408.74;30203 B09408.20;33628 B09408.21;33797 B09408.22;34153 B09408.23;34349 B09408.24;35028 B09408.41;35121 B09408.42;35321 B09408.43;35433 B09408.44;35802 B09408.45;35850 B09408.46;36065 B09408.47;36123 B09408.48;36193 B09408.25;36238 B09408.26;36314 B09408.27;36368 B09408.28;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-249837) 16777216, degreeTerms% "08015 1;08021 -1;17224 -1;17615 -1;19990 -1;20639 -1;20349 -1;20746 -1;23899 -1;24083 -1;25033 -1;25555 -1;28049 -1;29613 -1;29884 -1;30199 -1;33794 -1;34345 -1;25045 -1;25568 -1;28057 -1;29630 -1;29890 -1;30207 -1;33802 -1;34354 -1;35124 -1;35436 -1;35851 -1;36124 -1;36239 -1;36369 -1;36562 -1;36671 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08021 B09408.0;17224 B09408.57;17615 B09408.58;19990 B09408.70;20639 B09408.60;20349 B09408.2;20746 B09408.4;23899 B09408.6;24083 B09408.8;25033 B09408.34;25555 B09408.36;28049 B09408.38;29613 B09408.40;29884 B09408.10;30199 B09408.12;33794 B09408.14;34345 B09408.16;25045 B09408.71;25568 B09408.52;28057 B09408.72;29630 B09408.56;29890 B09408.18;30207 B09408.20;33802 B09408.22;34354 B09408.24;35124 B09408.42;35436 B09408.44;35851 B09408.46;36124 B09408.48;36239 B09408.26;36369 B09408.28;36562 B09408.30;36671 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-243815) 8388608, degreeTerms% "08015 1;08020 -1;17389 -1;17615 -1;20460 -1;20639 -1;20545 -1;20746 -1;24010 -1;24083 -1;25414 -1;25555 -1;29300 -1;29613 -1;30057 -1;30199 -1;34149 -1;34345 -1;25424 -1;25568 -1;29317 -1;29630 -1;30062 -1;30207 -1;34158 -1;34354 -1;35324 -1;35436 -1;36069 -1;36124 -1;36318 -1;36369 -1;36621 -1;36671 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08020 B09408.0;17389 B09408.62;17615 B09408.58;20460 B09408.69;20639 B09408.60;20545 B09408.3;20746 B09408.4;24010 B09408.7;24083 B09408.8;25414 B09408.35;25555 B09408.36;29300 B09408.39;29613 B09408.40;30057 B09408.11;30199 B09408.12;34149 B09408.15;34345 B09408.16;25424 B09408.51;25568 B09408.52;29317 B09408.55;29630 B09408.56;30062 B09408.19;30207 B09408.20;34158 B09408.23;34354 B09408.24;35324 B09408.43;35436 B09408.44;36069 B09408.47;36124 B09408.48;36318 B09408.27;36369 B09408.28;36621 B09408.31;36671 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-874921) 33554432, degreeTerms% "08015 1;08019 -1;19484 -1;19990 -1;20460 -1;20639 -1;23757 -1;23899 -1;24010 -1;24083 -1;27894 -1;28049 -1;29300 -1;29613 -1;33625 -1;33794 -1;34149 -1;34345 -1;27902 -1;28057 -1;29317 -1;29630 -1;33633 -1;33802 -1;34158 -1;34354 -1;35806 -1;35851 -1;36069 -1;36124 -1;36490 -1;36562 -1;36621 -1;36671 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08019 B09408.0;19484 B09408.67;19990 B09408.70;20460 B09408.69;20639 B09408.60;23757 B09408.5;23899 B09408.6;24010 B09408.7;24083 B09408.8;27894 B09408.37;28049 B09408.38;29300 B09408.39;29613 B09408.40;33625 B09408.13;33794 B09408.14;34149 B09408.15;34345 B09408.16;27902 B09408.53;28057 B09408.72;29317 B09408.55;29630 B09408.56;33633 B09408.21;33802 B09408.22;34158 B09408.23;34354 B09408.24;35806 B09408.45;35851 B09408.46;36069 B09408.47;36124 B09408.48;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1318755) 33554432, degreeTerms% "08015 1;08018 -1;20090 -1;20349 -1;20545 -1;20746 -1;23757 -1;23899 -1;24010 -1;24083 -1;29782 -1;29884 -1;30057 -1;30199 -1;33625 -1;33794 -1;34149 -1;34345 -1;29797 -1;29890 -1;30062 -1;30207 -1;33633 -1;33802 -1;34158 -1;34354 -1;36197 -1;36239 -1;36318 -1;36369 -1;36490 -1;36562 -1;36621 -1;36671 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08018 B09408.0;20090 B09408.1;20349 B09408.2;20545 B09408.3;20746 B09408.4;23757 B09408.5;23899 B09408.6;24010 B09408.7;24083 B09408.8;29782 B09408.9;29884 B09408.10;30057 B09408.11;30199 B09408.12;33625 B09408.13;33794 B09408.14;34149 B09408.15;34345 B09408.16;29797 B09408.17;29890 B09408.18;30062 B09408.19;30207 B09408.20;33633 B09408.21;33802 B09408.22;34158 B09408.23;34354 B09408.24;36197 B09408.25;36239 B09408.26;36318 B09408.27;36369 B09408.28;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2911459) 67108864, degreeTerms% "08015 1;08017 -1;24819 -1;25033 -1;25414 -1;25555 -1;27894 -1;28049 -1;29300 -1;29613 -1;29782 -1;29884 -1;30057 -1;30199 -1;33625 -1;33794 -1;34149 -1;34345 -1;35031 -1;35124 -1;35324 -1;35436 -1;35806 -1;35851 -1;36069 -1;36124 -1;36197 -1;36239 -1;36318 -1;36369 -1;36490 -1;36562 -1;36621 -1;36671 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08017 B09408.0;24819 B09408.33;25033 B09408.34;25414 B09408.35;25555 B09408.36;27894 B09408.37;28049 B09408.38;29300 B09408.39;29613 B09408.40;29782 B09408.9;29884 B09408.10;30057 B09408.11;30199 B09408.12;33625 B09408.13;33794 B09408.14;34149 B09408.15;34345 B09408.16;35031 B09408.41;35124 B09408.42;35324 B09408.43;35436 B09408.44;35806 B09408.45;35851 B09408.46;36069 B09408.47;36124 B09408.48;36197 B09408.25;36239 B09408.26;36318 B09408.27;36369 B09408.28;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-540783) 16777216, degreeTerms% "08015 1;08016 -1;24840 -1;25045 -1;25424 -1;25568 -1;27902 -1;28057 -1;29317 -1;29630 -1;29797 -1;29890 -1;30062 -1;30207 -1;33633 -1;33802 -1;34158 -1;34354 -1;35031 -1;35124 -1;35324 -1;35436 -1;35806 -1;35851 -1;36069 -1;36124 -1;36197 -1;36239 -1;36318 -1;36369 -1;36490 -1;36562 -1;36621 -1;36671 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08016 B09408.0;24840 B09408.49;25045 B09408.71;25424 B09408.51;25568 B09408.52;27902 B09408.53;28057 B09408.72;29317 B09408.55;29630 B09408.56;29797 B09408.17;29890 B09408.18;30062 B09408.19;30207 B09408.20;33633 B09408.21;33802 B09408.22;34158 B09408.23;34354 B09408.24;35031 B09408.41;35124 B09408.42;35324 B09408.43;35436 B09408.44;35806 B09408.45;35851 B09408.46;36069 B09408.47;36124 B09408.48;36197 B09408.25;36239 B09408.26;36318 B09408.27;36369 B09408.28;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1641393) 67108864, degreeTerms% "08022 1;08027 -1;17229 -1;17616 -1;19993 -1;20640 -1;20351 -1;20747 -1;23901 -1;24084 -1;25046 -2;25570 -2;28061 -2;29632 -2;29891 -2;30215 -2;33803 -2;34363 -2;35125 -1;35442 -1;35852 -1;36129 -1;36240 -1;36374 -1;36580 -1;36672 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08027 B09408.0;17229 B09408.57;17616 B09408.58;19993 B09408.59;20640 B09408.60;20351 B09408.2;20747 B09408.4;23901 B09408.6;24084 B09408.8;25046 B09408.78;25570 B09408.36;28061 B09408.61;29632 B09408.40;29891 B09408.79;30215 B09408.12;33803 B09408.14;34363 B09408.16;25046 B09408.71;25570 B09408.52;28061 B09408.54;29632 B09408.56;29891 B09408.73;30215 B09408.20;33803 B09408.22;34363 B09408.24;35125 B09408.42;35442 B09408.44;35852 B09408.46;36129 B09408.48;36240 B09408.26;36374 B09408.28;36580 B09408.30;36672 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1511889) 67108864, degreeTerms% "08022 1;08026 -1;17360 -1;17616 -1;20441 -1;20640 -1;20511 -1;20747 -1;23989 -1;24084 -1;25408 -2;25570 -2;29319 -2;29632 -2;30051 -2;30215 -2;34167 -2;34363 -2;35330 -1;35442 -1;36076 -1;36129 -1;36325 -1;36374 -1;36622 -1;36672 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08026 B09408.0;17360 B09408.62;17616 B09408.58;20441 B09408.63;20640 B09408.60;20511 B09408.3;20747 B09408.4;23989 B09408.64;24084 B09408.8;25408 B09408.65;25570 B09408.36;29319 B09408.39;29632 B09408.40;30051 B09408.75;30215 B09408.12;34167 B09408.15;34363 B09408.16;25408 B09408.66;25570 B09408.52;29319 B09408.55;29632 B09408.56;30051 B09408.74;30215 B09408.20;34167 B09408.23;34363 B09408.24;35330 B09408.43;35442 B09408.44;36076 B09408.47;36129 B09408.48;36325 B09408.27;36374 B09408.28;36622 B09408.31;36672 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1669459) 67108864, degreeTerms% "08022 1;08025 -1;19474 -1;19993 -1;20441 -1;20640 -1;23760 -1;23901 -1;23989 -1;24084 -1;27913 -2;28061 -2;29319 -2;29632 -2;33634 -2;33803 -2;34167 -2;34363 -2;35807 -1;35852 -1;36076 -1;36129 -1;36508 -1;36580 -1;36622 -1;36672 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08025 B09408.0;19474 B09408.67;19993 B09408.59;20441 B09408.63;20640 B09408.60;23760 B09408.5;23901 B09408.6;23989 B09408.64;24084 B09408.8;27913 B09408.37;28061 B09408.61;29319 B09408.39;29632 B09408.40;33634 B09408.13;33803 B09408.14;34167 B09408.15;34363 B09408.16;27913 B09408.53;28061 B09408.54;29319 B09408.55;29632 B09408.56;33634 B09408.21;33803 B09408.22;34167 B09408.23;34363 B09408.24;35807 B09408.45;35852 B09408.46;36076 B09408.47;36129 B09408.48;36508 B09408.29;36580 B09408.30;36622 B09408.31;36672 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1461797) 67108864, degreeTerms% "08022 1;08024 -1;20092 -1;20351 -1;20511 -1;20747 -1;23760 -1;23901 -1;23989 -1;24084 -1;29805 -2;29891 -2;30051 -2;30215 -2;33634 -2;33803 -2;34167 -2;34363 -2;36198 -1;36240 -1;36325 -1;36374 -1;36508 -1;36580 -1;36622 -1;36672 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08024 B09408.0;20092 B09408.1;20351 B09408.2;20511 B09408.3;20747 B09408.4;23760 B09408.5;23901 B09408.6;23989 B09408.64;24084 B09408.8;29805 B09408.9;29891 B09408.79;30051 B09408.75;30215 B09408.12;33634 B09408.13;33803 B09408.14;34167 B09408.15;34363 B09408.16;29805 B09408.17;29891 B09408.73;30051 B09408.74;30215 B09408.20;33634 B09408.21;33803 B09408.22;34167 B09408.23;34363 B09408.24;36198 B09408.25;36240 B09408.26;36325 B09408.27;36374 B09408.28;36508 B09408.29;36580 B09408.30;36622 B09408.31;36672 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-70015) 4194304, degreeTerms% "08022 1;08023 -1;24846 -1;25046 -1;25408 -1;25570 -1;27913 -1;28061 -1;29319 -1;29632 -1;29805 -1;29891 -1;30051 -1;30215 -1;33634 -1;33803 -1;34167 -1;34363 -1;35032 -1;35125 -1;35330 -1;35442 -1;35807 -1;35852 -1;36076 -1;36129 -1;36198 -1;36240 -1;36325 -1;36374 -1;36508 -1;36580 -1;36622 -1;36672 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08023 B09408.68;24846 B09408.33;25046 B09408.78;25408 B09408.65;25570 B09408.36;27913 B09408.37;28061 B09408.61;29319 B09408.39;29632 B09408.40;29805 B09408.9;29891 B09408.79;30051 B09408.75;30215 B09408.12;33634 B09408.13;33803 B09408.14;34167 B09408.15;34363 B09408.16;35032 B09408.41;35125 B09408.42;35330 B09408.43;35442 B09408.44;35807 B09408.45;35852 B09408.46;36076 B09408.47;36129 B09408.48;36198 B09408.25;36240 B09408.26;36325 B09408.27;36374 B09408.28;36508 B09408.29;36580 B09408.30;36622 B09408.31;36672 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-70015) 4194304, degreeTerms% "08022 1;08023 -1;24846 -1;25046 -1;25408 -1;25570 -1;27913 -1;28061 -1;29319 -1;29632 -1;29805 -1;29891 -1;30051 -1;30215 -1;33634 -1;33803 -1;34167 -1;34363 -1;35032 -1;35125 -1;35330 -1;35442 -1;35807 -1;35852 -1;36076 -1;36129 -1;36198 -1;36240 -1;36325 -1;36374 -1;36508 -1;36580 -1;36622 -1;36672 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-29893) 524288, degreeTerms% "08028 1;08034 -1;17230 -1;17617 -1;19994 -1;20642 -1;20352 -1;20749 -1;23902 -1;24086 -1;25047 -1;25571 -1;28062 -1;29634 -1;29892 -1;30216 -1;33804 -1;34364 -1;25048 -1;25572 -1;28063 -1;29635 -1;29893 -1;30217 -1;33805 -1;34365 -1;35126 -1;35443 -1;35853 -1;36130 -1;36241 -1;36375 -1;36581 -1;36673 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08034 B09408.0;17230 B09408.57;17617 B09408.58;19994 B09408.59;20642 B09408.60;20352 B09408.2;20749 B09408.4;23902 B09408.6;24086 B09408.8;25047 B09408.78;25571 B09408.36;28062 B09408.61;29634 B09408.40;29892 B09408.10;30216 B09408.12;33804 B09408.14;34364 B09408.16;25048 B09408.71;25572 B09408.52;28063 B09408.54;29635 B09408.56;29893 B09408.73;30217 B09408.20;33805 B09408.22;34365 B09408.24;35126 B09408.42;35443 B09408.44;35853 B09408.46;36130 B09408.48;36241 B09408.26;36375 B09408.28;36581 B09408.30;36673 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09456
end
