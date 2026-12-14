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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09600
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023
public import ENReplay.Keys.P016
public import ENReplay.Keys.P031
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P061

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-748931) 67108864, degreeTerms% "08208 1;08212 -1;17437 -1;17649 -1;20636 -2;20801 -2;24080 -1;24127 -1;25542 -1;25609 -1;30185 -2;30288 -2;34557 -1;34668 -1;25567 -1;25616 -1;30204 -2;30295 -2;34565 -1;34674 -1;35561 -1;35631 -1;36557 -2;36666 -2;36743 -1;36775 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08212 B09600.58;17437 B09600.59;17649 B09600.60;20636 B09600.2;20801 B09600.4;20636 B09600.61;20801 B09600.62;24080 B09600.6;24127 B09600.8;25542 B09600.35;25609 B09600.37;30185 B09600.10;30288 B09600.12;30185 B09600.39;30288 B09600.41;34557 B09600.14;34668 B09600.16;25567 B09600.51;25616 B09600.53;30204 B09600.18;30295 B09600.20;30204 B09600.55;30295 B09600.57;34565 B09600.22;34674 B09600.24;35561 B09600.43;35631 B09600.45;36557 B09600.26;36666 B09600.28;36557 B09600.47;36666 B09600.49;36743 B09600.30;36775 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-970969) 67108864, degreeTerms% "08208 1;08211 -1;20407 -1;20636 -2;20801 -1;23948 -1;24080 -2;24127 -1;29964 -1;30185 -2;30288 -1;34443 -1;34557 -2;34668 -1;29978 -1;30204 -2;30295 -1;34449 -1;34565 -2;34674 -1;36441 -1;36557 -2;36666 -1;36710 -1;36743 -2;36775 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08211 B09600.0;20407 B09600.1;20636 B09600.2;20636 B09600.3;20801 B09600.4;23948 B09600.5;24080 B09600.6;24080 B09600.7;24127 B09600.8;29964 B09600.9;30185 B09600.10;30185 B09600.11;30288 B09600.12;34443 B09600.13;34557 B09600.14;34557 B09600.15;34668 B09600.16;29978 B09600.17;30204 B09600.18;30204 B09600.19;30295 B09600.20;34449 B09600.21;34565 B09600.22;34565 B09600.23;34674 B09600.24;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-970969) 67108864, degreeTerms% "08208 1;08211 -1;20407 -1;20636 -2;20801 -1;23948 -1;24080 -2;24127 -1;29964 -1;30185 -2;30288 -1;34443 -1;34557 -2;34668 -1;29978 -1;30204 -2;30295 -1;34449 -1;34565 -2;34674 -1;36441 -1;36557 -2;36666 -1;36710 -1;36743 -2;36775 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-662153) 67108864, degreeTerms% "08208 1;08210 -1;25342 -1;25542 -2;25609 -1;29964 -2;30185 -4;30288 -2;34443 -1;34557 -2;34668 -1;35489 -1;35561 -2;35631 -1;36441 -2;36557 -4;36666 -2;36710 -1;36743 -2;36775 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08210 B09600.33;25342 B09600.34;25542 B09600.35;25542 B09600.36;25609 B09600.37;29964 B09600.9;30185 B09600.10;30185 B09600.11;30288 B09600.12;29964 B09600.38;30185 B09600.39;30185 B09600.40;30288 B09600.41;34443 B09600.13;34557 B09600.14;34557 B09600.15;34668 B09600.16;35489 B09600.42;35561 B09600.43;35561 B09600.44;35631 B09600.45;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36441 B09600.46;36557 B09600.47;36557 B09600.48;36666 B09600.49;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1433437) 67108864, degreeTerms% "08208 1;08209 -1;25356 -1;25567 -2;25616 -1;29978 -2;30204 -4;30295 -2;34449 -1;34565 -2;34674 -1;35489 -1;35561 -2;35631 -1;36441 -2;36557 -4;36666 -2;36710 -1;36743 -2;36775 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08209 B09600.33;25356 B09600.50;25567 B09600.51;25567 B09600.52;25616 B09600.53;29978 B09600.17;30204 B09600.18;30204 B09600.19;30295 B09600.20;29978 B09600.54;30204 B09600.55;30204 B09600.56;30295 B09600.57;34449 B09600.21;34565 B09600.22;34565 B09600.23;34674 B09600.24;35489 B09600.42;35561 B09600.43;35561 B09600.44;35631 B09600.45;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36441 B09600.46;36557 B09600.47;36557 B09600.48;36666 B09600.49;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-352631) 33554432, degreeTerms% "08213 1;08216 -1;17438 -1;17650 -1;20637 -2;20802 -2;24081 -1;24128 -1;25544 -1;25612 -2;30187 -2;30290 -4;34558 -1;34669 -2;25565 -1;30202 -2;34564 -1;35562 -1;35632 -1;36558 -2;36667 -2;36744 -1;36776 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08216 B09600.85;17438 B09600.59;17650 B09600.60;20637 B09600.2;20802 B09600.4;20637 B09600.61;20802 B09600.62;24081 B09600.6;24128 B09600.8;25544 B09600.35;25612 B09600.37;30187 B09600.10;30290 B09600.12;30187 B09600.39;30290 B09600.41;34558 B09600.14;34669 B09600.16;25565 B09600.51;25612 B09600.86;30202 B09600.18;30290 B09600.87;30202 B09600.55;30290 B09600.74;34564 B09600.22;34669 B09600.88;35562 B09600.43;35632 B09600.45;36558 B09600.26;36667 B09600.28;36558 B09600.47;36667 B09600.49;36744 B09600.30;36776 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-352631) 33554432, degreeTerms% "08213 1;08216 -1;17438 -1;17650 -1;20637 -2;20802 -2;24081 -1;24128 -1;25565 -1;25612 -2;30202 -2;30290 -4;34564 -1;34669 -2;25544 -1;30187 -2;34558 -1;35562 -1;35632 -1;36558 -2;36667 -2;36744 -1;36776 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08216 B09600.85;17438 B09600.59;17650 B09600.60;20637 B09600.2;20802 B09600.4;20637 B09600.61;20802 B09600.62;24081 B09600.6;24128 B09600.8;25544 B09600.35;25612 B09600.37;30187 B09600.10;30290 B09600.12;30187 B09600.39;30290 B09600.41;34558 B09600.14;34669 B09600.16;25565 B09600.51;25612 B09600.86;30202 B09600.18;30290 B09600.87;30202 B09600.55;30290 B09600.74;34564 B09600.22;34669 B09600.88;35562 B09600.43;35632 B09600.45;36558 B09600.26;36667 B09600.28;36558 B09600.47;36667 B09600.49;36744 B09600.30;36776 B09600.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-234185) 67108864, degreeTerms% "08213 1;08215 -1;20408 -1;20637 -2;20802 -1;23949 -1;24081 -2;24128 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -2;34558 -2;34564 -2;34669 -2;36442 -1;36558 -2;36667 -1;36711 -1;36744 -2;36776 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08215 B09600.0;20408 B09600.1;20637 B09600.2;20637 B09600.89;20802 B09600.4;23949 B09600.5;24081 B09600.6;24081 B09600.90;24128 B09600.8;29966 B09600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;29966 B09600.91;30202 B09600.18;30187 B09600.19;30290 B09600.87;34444 B09600.92;34564 B09600.22;34558 B09600.23;34669 B09600.88;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-234185) 67108864, degreeTerms% "08213 1;08215 -1;20408 -1;20637 -2;20802 -1;23949 -1;24081 -2;24128 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -2;34558 -2;34564 -2;34669 -2;36442 -1;36558 -2;36667 -1;36711 -1;36744 -2;36776 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-207929) 16777216, degreeTerms% "08213 1;08214 -1;25344 -1;25544 -1;25565 -1;25612 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -1;34558 -1;34564 -1;34669 -1;35490 -1;35562 -2;35632 -1;36442 -2;36558 -4;36667 -2;36711 -1;36744 -2;36776 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08214 B09600.85;25344 B09600.34;25544 B09600.35;25565 B09600.36;25612 B09600.37;29966 B09600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;29966 B09600.38;30187 B09600.39;30202 B09600.40;30290 B09600.41;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;35490 B09600.42;35562 B09600.43;35562 B09600.95;35632 B09600.45;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36442 B09600.46;36558 B09600.47;36558 B09600.96;36667 B09600.49;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-207929) 16777216, degreeTerms% "08213 1;08214 -1;25344 -1;25565 -1;25544 -1;25612 -1;29966 -2;30202 -2;30187 -2;30290 -2;34444 -1;34564 -1;34558 -1;34669 -1;35490 -1;35562 -2;35632 -1;36442 -2;36558 -4;36667 -2;36711 -1;36744 -2;36776 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08214 B09600.85;25344 B09600.34;25544 B09600.35;25565 B09600.36;25612 B09600.37;29966 B09600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;29966 B09600.38;30187 B09600.39;30202 B09600.40;30290 B09600.41;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;35490 B09600.42;35562 B09600.43;35562 B09600.95;35632 B09600.45;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36442 B09600.46;36558 B09600.47;36558 B09600.96;36667 B09600.49;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-370923) 33554432, degreeTerms% "08217 1;08222 -1;17439 -1;17651 -1;20638 -2;20803 -2;24082 -1;24129 -1;25546 -1;25614 -1;30189 -2;30292 -2;34561 -1;34672 -1;25569 -1;25617 -1;30206 -2;30297 -2;34568 -1;34677 -1;35565 -1;35635 -1;36562 -2;36671 -2;36745 -1;36777 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08222 B09600.33;17439 B09600.59;17651 B09600.60;20638 B09600.2;20803 B09600.4;20638 B09600.61;20803 B09600.62;24082 B09600.6;24129 B09600.8;25546 B09600.35;25614 B09600.37;30189 B09600.10;30292 B09600.12;30189 B09600.39;30292 B09600.41;34561 B09600.14;34672 B09600.16;25569 B09600.51;25617 B09600.64;30206 B09600.18;30297 B09600.20;30206 B09600.55;30297 B09600.57;34568 B09600.22;34677 B09600.24;35565 B09600.43;35635 B09600.45;36562 B09600.26;36671 B09600.28;36562 B09600.47;36671 B09600.49;36745 B09600.30;36777 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-972241) 67108864, degreeTerms% "08217 1;08221 -1;17450 -1;17651 -1;20651 -2;20803 -2;24092 -1;24129 -1;25574 -1;25614 -1;30219 -2;30292 -2;34581 -1;34672 -1;25582 -1;25617 -1;30228 -2;30297 -2;34585 -1;34677 -1;35575 -1;35635 -1;36579 -2;36671 -2;36757 -1;36777 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08221 B09600.33;17450 B09600.68;17651 B09600.60;20651 B09600.3;20803 B09600.4;20651 B09600.69;20803 B09600.62;24092 B09600.7;24129 B09600.8;25574 B09600.36;25614 B09600.37;30219 B09600.11;30292 B09600.12;30219 B09600.40;30292 B09600.41;34581 B09600.15;34672 B09600.16;25582 B09600.52;25617 B09600.64;30228 B09600.19;30297 B09600.20;30228 B09600.56;30297 B09600.57;34585 B09600.23;34677 B09600.24;35575 B09600.44;35635 B09600.45;36579 B09600.27;36671 B09600.28;36579 B09600.48;36671 B09600.49;36757 B09600.31;36777 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-9217) 33554432, degreeTerms% "08217 1;08220 -1;20409 -1;20638 -1;20651 -1;20803 -1;23950 -1;24082 -1;24092 -1;24129 -1;29968 -1;30189 -1;30219 -1;30292 -1;34447 -1;34561 -1;34581 -1;34672 -1;29980 -1;30206 -1;30228 -1;30297 -1;34452 -1;34568 -1;34585 -1;34677 -1;36446 -1;36562 -1;36579 -1;36671 -1;36715 -1;36745 -1;36757 -1;36777 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08220 B09600.0;20409 B09600.1;20638 B09600.2;20651 B09600.3;20803 B09600.4;23950 B09600.5;24082 B09600.6;24092 B09600.7;24129 B09600.8;29968 B09600.9;30189 B09600.10;30219 B09600.11;30292 B09600.12;34447 B09600.13;34561 B09600.14;34581 B09600.15;34672 B09600.16;29980 B09600.17;30206 B09600.18;30228 B09600.19;30297 B09600.20;34452 B09600.21;34568 B09600.22;34585 B09600.23;34677 B09600.24;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-9217) 33554432, degreeTerms% "08217 1;08220 -1;20409 -1;20638 -1;20651 -1;20803 -1;23950 -1;24082 -1;24092 -1;24129 -1;29968 -1;30189 -1;30219 -1;30292 -1;34447 -1;34561 -1;34581 -1;34672 -1;29980 -1;30206 -1;30228 -1;30297 -1;34452 -1;34568 -1;34585 -1;34677 -1;36446 -1;36562 -1;36579 -1;36671 -1;36715 -1;36745 -1;36757 -1;36777 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-339989) 67108864, degreeTerms% "08217 1;08219 -1;25346 -1;25546 -1;25574 -1;25614 -1;29968 -2;30189 -2;30219 -2;30292 -2;34447 -1;34561 -1;34581 -1;34672 -1;35493 -1;35565 -1;35575 -1;35635 -1;36446 -2;36562 -2;36579 -2;36671 -2;36715 -1;36745 -1;36757 -1;36777 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08219 B09600.33;25346 B09600.34;25546 B09600.35;25574 B09600.36;25614 B09600.37;29968 B09600.9;30189 B09600.10;30219 B09600.11;30292 B09600.12;29968 B09600.38;30189 B09600.39;30219 B09600.40;30292 B09600.41;34447 B09600.13;34561 B09600.14;34581 B09600.15;34672 B09600.16;35493 B09600.42;35565 B09600.43;35575 B09600.44;35635 B09600.45;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36446 B09600.46;36562 B09600.47;36579 B09600.48;36671 B09600.49;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-368067) 67108864, degreeTerms% "08217 1;08218 -1;25358 -1;25569 -1;25582 -1;25617 -1;29980 -2;30206 -2;30228 -2;30297 -2;34452 -1;34568 -1;34585 -1;34677 -1;35493 -1;35565 -1;35575 -1;35635 -1;36446 -2;36562 -2;36579 -2;36671 -2;36715 -1;36745 -1;36757 -1;36777 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08218 B09600.33;25358 B09600.50;25569 B09600.51;25582 B09600.52;25617 B09600.64;29980 B09600.17;30206 B09600.18;30228 B09600.19;30297 B09600.20;29980 B09600.54;30206 B09600.55;30228 B09600.56;30297 B09600.57;34452 B09600.21;34568 B09600.22;34585 B09600.23;34677 B09600.24;35493 B09600.42;35565 B09600.43;35575 B09600.44;35635 B09600.45;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36446 B09600.46;36562 B09600.47;36579 B09600.48;36671 B09600.49;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-446443) 67108864, degreeTerms% "08223 1;08226 -1;17451 -1;17652 -1;20653 -2;20804 -2;24094 -1;24130 -1;25585 -2;25618 -2;30233 -4;30300 -4;34592 -2;34684 -2;35579 -1;35639 -1;36586 -2;36678 -2;36758 -1;36778 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08226 B09600.58;17451 B09600.59;17652 B09600.60;20653 B09600.2;20804 B09600.4;20653 B09600.61;20804 B09600.62;24094 B09600.6;24130 B09600.8;25585 B09600.35;25618 B09600.63;30233 B09600.10;30300 B09600.12;30233 B09600.39;30300 B09600.41;34592 B09600.14;34684 B09600.16;25585 B09600.51;25618 B09600.64;30233 B09600.18;30300 B09600.20;30233 B09600.55;30300 B09600.57;34592 B09600.22;34684 B09600.24;35579 B09600.43;35639 B09600.45;36586 B09600.26;36678 B09600.28;36586 B09600.47;36678 B09600.49;36758 B09600.30;36778 B09600.32"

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-446443) 67108864, degreeTerms% "08223 1;08226 -1;17451 -1;17652 -1;20653 -2;20804 -2;24094 -1;24130 -1;25585 -2;25618 -2;30233 -4;30300 -4;34592 -2;34684 -2;35579 -1;35639 -1;36586 -2;36678 -2;36758 -1;36778 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1160627) 67108864, degreeTerms% "08223 1;08225 -1;20411 -1;20653 -2;20804 -1;23952 -1;24094 -2;24130 -1;29985 -2;30233 -4;30300 -2;34459 -2;34592 -4;34684 -2;36453 -1;36586 -2;36678 -1;36723 -1;36758 -2;36778 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08225 B09600.0;20411 B09600.1;20653 B09600.2;20653 B09600.3;20804 B09600.4;23952 B09600.5;24094 B09600.6;24094 B09600.7;24130 B09600.8;29985 B09600.9;30233 B09600.10;30233 B09600.11;30300 B09600.12;34459 B09600.13;34592 B09600.14;34592 B09600.15;34684 B09600.16;29985 B09600.17;30233 B09600.18;30233 B09600.19;30300 B09600.20;34459 B09600.21;34592 B09600.22;34592 B09600.23;34684 B09600.24;36453 B09600.25;36586 B09600.26;36586 B09600.27;36678 B09600.28;36723 B09600.29;36758 B09600.30;36758 B09600.31;36778 B09600.32"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-1160627) 67108864, degreeTerms% "08223 1;08225 -1;20411 -1;20653 -2;20804 -1;23952 -1;24094 -2;24130 -1;29985 -2;30233 -4;30300 -2;34459 -2;34592 -4;34684 -2;36453 -1;36586 -2;36678 -1;36723 -1;36758 -2;36778 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141429) 33554432, degreeTerms% "08223 1;08224 -1;25361 -1;25585 -2;25618 -1;29985 -2;30233 -4;30300 -2;34459 -1;34592 -2;34684 -1;35497 -1;35579 -2;35639 -1;36453 -2;36586 -4;36678 -2;36723 -1;36758 -2;36778 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08224 B09600.65;25361 B09600.34;25585 B09600.35;25585 B09600.36;25618 B09600.63;29985 B09600.9;30233 B09600.10;30233 B09600.11;30300 B09600.12;29985 B09600.38;30233 B09600.39;30233 B09600.40;30300 B09600.41;34459 B09600.13;34592 B09600.14;34592 B09600.15;34684 B09600.16;35497 B09600.42;35579 B09600.43;35579 B09600.44;35639 B09600.45;36453 B09600.25;36586 B09600.26;36586 B09600.27;36678 B09600.28;36453 B09600.46;36586 B09600.47;36586 B09600.48;36678 B09600.49;36723 B09600.29;36758 B09600.30;36758 B09600.31;36778 B09600.32"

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-141429) 33554432, degreeTerms% "08223 1;08224 -1;25361 -1;25585 -2;25618 -1;29985 -2;30233 -4;30300 -2;34459 -1;34592 -2;34684 -1;35497 -1;35579 -2;35639 -1;36453 -2;36586 -4;36678 -2;36723 -1;36758 -2;36778 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (13403) 33554432, degreeTerms% "02718 1;02719 -1;08233 -1;09804 -1;10357 -1;11079 -1;09986 -1;13058 -1;13521 -1;13897 -1;10378 -1;13602 -1;14652 -1;14782 -1;11247 -1;14040 -1;14870 -1;15103 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02719 B09600.97;08233 B09600.98;09804 B09600.99;09986 B09600.100;13058 B09600.101;10357 B09600.102;11079 B09600.103;13521 B09600.104;13897 B09600.105;10378 B09600.106;13602 B09600.107;11247 B09600.108;14040 B09600.109;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (11193) 524288, degreeTerms% "02718 1;02733 -1;05583 -1;09804 -1;07751 -1;11079 -1;07680 -1;13058 -1;10580 -1;13897 -1;09668 -1;13602 -1;12930 -1;14782 -1;10685 -1;14040 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02733 B09600.97;05583 B09600.114;07680 B09600.115;07751 B09600.116;10580 B09600.117;09668 B09600.118;10685 B09600.119;12930 B09600.120;13770 B09600.121;09804 B09600.99;13058 B09600.101;11079 B09600.103;13897 B09600.105;13602 B09600.107;14040 B09600.109;14782 B09600.111;15103 B09600.113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (128713) 33554432, degreeTerms% "02718 1;02724 -1;06364 -1;10357 -1;07751 -1;11079 -1;09733 -1;13521 -1;10580 -1;13897 -1;12567 -1;14652 -1;12930 -1;14782 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02724 B09600.97;06364 B09600.122;07751 B09600.116;09733 B09600.123;10580 B09600.117;12567 B09600.124;12930 B09600.120;12986 B09600.125;13770 B09600.121;10357 B09600.102;11079 B09600.103;13521 B09600.104;13897 B09600.105;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-18719) 16777216, degreeTerms% "02718 1;02728 -1;05667 -1;09986 -1;07680 -1;13058 -1;09733 -1;13521 -1;10580 -1;13897 -1;07863 -1;11247 -1;10685 -1;14040 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02728 B09600.97;05667 B09600.126;07680 B09600.115;09733 B09600.123;10580 B09600.117;07863 B09600.127;10685 B09600.119;12986 B09600.125;13770 B09600.121;09986 B09600.100;13058 B09600.101;13521 B09600.104;13897 B09600.105;11247 B09600.108;14040 B09600.109;14870 B09600.112;15103 B09600.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-242291) 8388608, degreeTerms% "02718 1;02721 -1;06399 -1;10378 -1;09668 -1;13602 -1;12567 -1;14652 -1;12930 -1;14782 -1;07863 -1;11247 -1;10685 -1;14040 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02721 B09600.97;06399 B09600.128;09668 B09600.118;07863 B09600.127;10685 B09600.119;12567 B09600.124;12930 B09600.120;12986 B09600.125;13770 B09600.121;10378 B09600.106;13602 B09600.107;11247 B09600.108;14040 B09600.109;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.113"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (821171) 67108864, degreeTerms% "08227 1;08233 -1;17679 -1;19053 -1;19098 -1;20823 -1;19062 -1;26027 -1;26171 -1;30324 -1;19107 -1;26161 -1;26282 -1;30519 -1;20830 -1;30332 -1;30540 -1;36825 -1;32057 -1;32210 -1;32614 -1;33161 -1;32262 -1;37015 -1;37061 -1;37177 -1;32639 -1;37071 -1;37230 -1;37366 -1;33224 -1;37184 -1;37373 -1;37477 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08233 B09600.129;17679 B09600.130;19053 B09600.131;19098 B09600.132;20823 B09600.133;19062 B09600.134;26027 B09600.135;26171 B09600.136;30324 B09600.137;19107 B09600.138;26161 B09600.139;26282 B09600.140;30519 B09600.141;20830 B09600.142;30332 B09600.143;30540 B09600.144;36825 B09600.145;32057 B09600.146;32210 B09600.147;32614 B09600.148;33161 B09600.149;32262 B09600.150;37015 B09600.151;37061 B09600.152;37177 B09600.153;32639 B09600.154;37071 B09600.155;37230 B09600.156;37366 B09600.157;33224 B09600.158;37184 B09600.159;37373 B09600.160;37477 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-393817) 33554432, degreeTerms% "08227 1;08232 -1;18083 -1;19053 -1;20033 -1;20823 -1;24654 -1;26027 -1;28135 -1;30324 -1;25738 -1;26161 -1;30417 -1;30519 -1;28184 -1;30332 -1;36779 -1;36825 -1;27610 -1;32210 -1;29699 -1;33161 -1;34916 -1;37015 -1;37097 -1;37177 -1;37043 -1;37071 -1;37288 -1;37366 -1;37121 -1;37184 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08232 B09600.129;18083 B09600.162;19053 B09600.131;20033 B09600.163;20823 B09600.133;24654 B09600.164;26027 B09600.135;28135 B09600.165;30324 B09600.137;25738 B09600.166;26161 B09600.139;30417 B09600.167;30519 B09600.141;28184 B09600.168;30332 B09600.143;36779 B09600.169;36825 B09600.145;27610 B09600.170;32210 B09600.147;29699 B09600.171;33161 B09600.149;34916 B09600.172;37015 B09600.151;37097 B09600.173;37177 B09600.153;37043 B09600.174;37071 B09600.155;37288 B09600.175;37366 B09600.157;37121 B09600.176;37184 B09600.159;37422 B09600.177;37477 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-301553) 33554432, degreeTerms% "08227 1;08231 -1;18452 -1;19098 -1;20033 -1;20823 -1;25747 -1;26171 -1;28135 -1;30324 -1;25838 -1;26282 -1;30417 -1;30519 -1;30425 -1;30540 -1;36779 -1;36825 -1;28457 -1;32614 -1;29699 -1;33161 -1;37037 -1;37061 -1;37097 -1;37177 -1;37205 -1;37230 -1;37288 -1;37366 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08231 B09600.129;18452 B09600.178;19098 B09600.132;20033 B09600.163;20823 B09600.133;25747 B09600.179;26171 B09600.136;28135 B09600.165;30324 B09600.137;25838 B09600.180;26282 B09600.140;30417 B09600.167;30519 B09600.141;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B09600.145;28457 B09600.182;32614 B09600.148;29699 B09600.171;33161 B09600.149;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B09600.153;37205 B09600.184;37230 B09600.156;37288 B09600.175;37366 B09600.157;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1017501) 67108864, degreeTerms% "08227 1;08230 -1;18109 -1;19062 -1;24654 -1;26027 -1;25747 -1;26171 -1;28135 -1;30324 -1;20061 -1;20830 -1;28184 -1;30332 -1;30425 -1;30540 -1;36779 -1;36825 -1;27634 -1;32262 -1;34916 -1;37015 -1;37037 -1;37061 -1;37097 -1;37177 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08230 B09600.129;18109 B09600.186;19062 B09600.134;24654 B09600.164;26027 B09600.135;25747 B09600.179;26171 B09600.136;28135 B09600.165;30324 B09600.137;20061 B09600.187;20830 B09600.142;28184 B09600.168;30332 B09600.143;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B09600.145;27634 B09600.188;32262 B09600.150;34916 B09600.172;37015 B09600.151;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B09600.153;29751 B09600.189;33224 B09600.158;37121 B09600.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-439483) 67108864, degreeTerms% "08227 1;08229 -1;18457 -1;19107 -1;25738 -1;26161 -1;25838 -1;26282 -1;30417 -1;30519 -1;20061 -1;20830 -1;28184 -1;30332 -1;30425 -1;30540 -1;36779 -1;36825 -1;28477 -1;32639 -1;37043 -1;37071 -1;37205 -1;37230 -1;37288 -1;37366 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08229 B09600.129;18457 B09600.190;19107 B09600.138;25738 B09600.166;26161 B09600.139;25838 B09600.180;26282 B09600.140;30417 B09600.167;30519 B09600.141;20061 B09600.187;20830 B09600.142;28184 B09600.168;30332 B09600.143;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B09600.145;28477 B09600.191;32639 B09600.154;37043 B09600.174;37071 B09600.155;37205 B09600.184;37230 B09600.156;37288 B09600.175;37366 B09600.157;29751 B09600.189;33224 B09600.158;37121 B09600.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2542081) 67108864, degreeTerms% "08227 1;08228 -1;25978 -1;32057 -1;27610 -1;32210 -1;28457 -1;32614 -1;29699 -1;33161 -1;27634 -1;32262 -1;34916 -1;37015 -1;37037 -1;37061 -1;37097 -1;37177 -1;28477 -1;32639 -1;37043 -1;37071 -1;37205 -1;37230 -1;37288 -1;37366 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08228 B09600.129;25978 B09600.192;32057 B09600.146;27610 B09600.170;32210 B09600.147;28457 B09600.182;32614 B09600.148;29699 B09600.171;33161 B09600.149;27634 B09600.188;32262 B09600.150;34916 B09600.172;37015 B09600.151;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B09600.153;28477 B09600.191;32639 B09600.154;37043 B09600.174;37071 B09600.155;37205 B09600.184;37230 B09600.156;37288 B09600.175;37366 B09600.157;29751 B09600.189;33224 B09600.158;37121 B09600.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2917073) 67108864, degreeTerms% "02739 1;02740 -1;08238 -1;09832 -2;10364 -2;11112 -2;13092 -1;13554 -2;13928 -2;14658 -1;14821 -2;15110 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02740 B09600.97;08238 B09600.98;09832 B09600.99;09832 B09600.100;13092 B09600.101;10364 B09600.193;11112 B09600.103;13554 B09600.104;13928 B09600.105;10364 B09600.106;13554 B09600.194;11112 B09600.108;13928 B09600.109;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.113"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-251983) 33554432, degreeTerms% "02739 1;02746 -1;05604 -1;09832 -1;07777 -1;11112 -1;07693 -1;13092 -1;10601 -2;13928 -2;09701 -1;13554 -1;12942 -1;14821 -1;13777 -1;15110 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02746 B09600.197;05604 B09600.114;07693 B09600.115;07777 B09600.116;10601 B09600.117;09701 B09600.118;10601 B09600.119;12942 B09600.120;13777 B09600.121;09832 B09600.99;13092 B09600.101;11112 B09600.103;13928 B09600.105;13554 B09600.194;13928 B09600.109;14821 B09600.111;15110 B09600.113"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2091225) 67108864, degreeTerms% "02739 1;02742 -1;06378 -1;10364 -1;07777 -1;11112 -1;09701 -1;13554 -1;10601 -1;13928 -1;12574 -1;14658 -1;12942 -2;14821 -2;13777 -1;15110 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02742 B09600.197;06378 B09600.122;07777 B09600.116;09701 B09600.198;10601 B09600.117;12574 B09600.124;12942 B09600.120;12942 B09600.125;13777 B09600.121;10364 B09600.193;11112 B09600.103;13554 B09600.104;13928 B09600.105;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-251983) 33554432, degreeTerms% "02739 1;02746 -1;05604 -1;09832 -1;07693 -1;13092 -1;09701 -1;13554 -1;10601 -2;13928 -2;07777 -1;11112 -1;12942 -1;14821 -1;13777 -1;15110 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02746 B09600.197;05604 B09600.114;07693 B09600.115;07777 B09600.116;10601 B09600.117;09701 B09600.118;10601 B09600.119;12942 B09600.120;13777 B09600.121;09832 B09600.99;13092 B09600.101;11112 B09600.103;13928 B09600.105;13554 B09600.194;13928 B09600.109;14821 B09600.111;15110 B09600.113"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2091225) 67108864, degreeTerms% "02739 1;02742 -1;06378 -1;10364 -1;09701 -1;13554 -1;12574 -1;14658 -1;12942 -2;14821 -2;07777 -1;11112 -1;10601 -1;13928 -1;13777 -1;15110 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02742 B09600.197;06378 B09600.122;07777 B09600.116;09701 B09600.198;10601 B09600.117;12574 B09600.124;12942 B09600.120;12942 B09600.125;13777 B09600.121;10364 B09600.193;11112 B09600.103;13554 B09600.104;13928 B09600.105;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-248215) 33554432, degreeTerms% "08234 1;08238 -1;17680 -1;19054 -2;19099 -2;20824 -2;26028 -1;26162 -2;30325 -2;26283 -1;30521 -2;36826 -1;32063 -1;32218 -2;32619 -2;33170 -2;37016 -1;37062 -2;37178 -2;37231 -1;37367 -2;37478 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08238 B09600.199;17680 B09600.130;19054 B09600.131;19099 B09600.132;20824 B09600.133;19054 B09600.134;26028 B09600.135;26162 B09600.136;30325 B09600.137;19099 B09600.138;26162 B09600.139;26283 B09600.140;30521 B09600.141;20824 B09600.142;30325 B09600.143;30521 B09600.144;36826 B09600.145;32063 B09600.146;32218 B09600.147;32619 B09600.148;33170 B09600.149;32218 B09600.150;37016 B09600.151;37062 B09600.152;37178 B09600.153;32619 B09600.154;37062 B09600.155;37231 B09600.156;37367 B09600.157;33170 B09600.158;37178 B09600.159;37367 B09600.160;37478 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-715225) 67108864, degreeTerms% "08234 1;08237 -1;18087 -1;19054 -1;20038 -1;20824 -1;24657 -1;26028 -1;28142 -2;30325 -2;25739 -1;26162 -1;30418 -1;30521 -1;36780 -1;36826 -1;27618 -1;32218 -1;29707 -1;33170 -1;34918 -1;37016 -1;37105 -2;37178 -2;37038 -1;37062 -1;37289 -1;37367 -1;37423 -1;37478 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08237 B09600.199;18087 B09600.162;19054 B09600.131;20038 B09600.163;20824 B09600.133;24657 B09600.164;26028 B09600.135;28142 B09600.165;30325 B09600.137;25739 B09600.166;26162 B09600.139;30418 B09600.167;30521 B09600.141;28142 B09600.168;30325 B09600.143;36780 B09600.169;36826 B09600.145;27618 B09600.170;32218 B09600.147;29707 B09600.171;33170 B09600.149;34918 B09600.172;37016 B09600.151;37105 B09600.173;37178 B09600.153;37038 B09600.174;37062 B09600.155;37289 B09600.175;37367 B09600.157;37105 B09600.200;37178 B09600.159;37423 B09600.177;37478 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1338919) 33554432, degreeTerms% "08234 1;08236 -1;18453 -1;19099 -1;20038 -1;20824 -1;25739 -1;26162 -1;28142 -1;30325 -1;25839 -1;26283 -1;30418 -2;30521 -2;36780 -1;36826 -1;28462 -1;32619 -1;29707 -1;33170 -1;37038 -1;37062 -1;37105 -1;37178 -1;37206 -1;37231 -1;37289 -2;37367 -2;37423 -1;37478 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08236 B09600.199;18453 B09600.178;19099 B09600.132;20038 B09600.163;20824 B09600.133;25739 B09600.179;26162 B09600.136;28142 B09600.165;30325 B09600.137;25839 B09600.180;26283 B09600.140;30418 B09600.167;30521 B09600.141;30418 B09600.181;30521 B09600.144;36780 B09600.169;36826 B09600.145;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B09600.153;37206 B09600.184;37231 B09600.156;37289 B09600.175;37367 B09600.157;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-715225) 67108864, degreeTerms% "08234 1;08237 -1;18087 -1;19054 -1;24657 -1;26028 -1;25739 -1;26162 -1;28142 -2;30325 -2;20038 -1;20824 -1;30418 -1;30521 -1;36780 -1;36826 -1;27618 -1;32218 -1;34918 -1;37016 -1;37038 -1;37062 -1;37105 -2;37178 -2;29707 -1;33170 -1;37289 -1;37367 -1;37423 -1;37478 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08237 B09600.199;18087 B09600.162;19054 B09600.131;20038 B09600.163;20824 B09600.133;24657 B09600.164;26028 B09600.135;28142 B09600.165;30325 B09600.137;25739 B09600.166;26162 B09600.139;30418 B09600.167;30521 B09600.141;28142 B09600.168;30325 B09600.143;36780 B09600.169;36826 B09600.145;27618 B09600.170;32218 B09600.147;29707 B09600.171;33170 B09600.149;34918 B09600.172;37016 B09600.151;37105 B09600.173;37178 B09600.153;37038 B09600.174;37062 B09600.155;37289 B09600.175;37367 B09600.157;37105 B09600.200;37178 B09600.159;37423 B09600.177;37478 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1338919) 33554432, degreeTerms% "08234 1;08236 -1;18453 -1;19099 -1;25739 -1;26162 -1;25839 -1;26283 -1;30418 -2;30521 -2;20038 -1;20824 -1;28142 -1;30325 -1;36780 -1;36826 -1;28462 -1;32619 -1;37038 -1;37062 -1;37206 -1;37231 -1;37289 -2;37367 -2;29707 -1;33170 -1;37105 -1;37178 -1;37423 -1;37478 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08236 B09600.199;18453 B09600.178;19099 B09600.132;20038 B09600.163;20824 B09600.133;25739 B09600.179;26162 B09600.136;28142 B09600.165;30325 B09600.137;25839 B09600.180;26283 B09600.140;30418 B09600.167;30521 B09600.141;30418 B09600.181;30521 B09600.144;36780 B09600.169;36826 B09600.145;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B09600.153;37206 B09600.184;37231 B09600.156;37289 B09600.175;37367 B09600.157;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1281177) 33554432, degreeTerms% "08234 1;08235 -1;25979 -1;32063 -1;27618 -2;32218 -2;28462 -2;32619 -2;29707 -2;33170 -2;34918 -1;37016 -1;37038 -2;37062 -2;37105 -2;37178 -2;37206 -1;37231 -1;37289 -2;37367 -2;37423 -1;37478 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08235 B09600.199;25979 B09600.192;32063 B09600.146;27618 B09600.170;32218 B09600.147;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;27618 B09600.188;32218 B09600.150;34918 B09600.172;37016 B09600.151;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B09600.153;28462 B09600.191;32619 B09600.154;37038 B09600.174;37062 B09600.155;37206 B09600.184;37231 B09600.156;37289 B09600.175;37367 B09600.157;29707 B09600.189;33170 B09600.158;37105 B09600.200;37178 B09600.159;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-223171) 16777216, degreeTerms% "08239 1;08245 -1;17681 -1;19056 -1;19101 -1;20825 -1;19064 -1;26030 -1;26173 -1;30326 -1;19109 -1;26164 -1;26285 -1;30522 -1;20832 -1;30334 -1;30541 -1;36827 -1;32062 -1;32217 -1;32618 -1;33169 -1;32260 -1;37017 -1;37063 -1;37179 -1;32637 -1;37072 -1;37232 -1;37368 -1;33222 -1;37185 -1;37374 -1;37479 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08245 B09600.129;17681 B09600.130;19056 B09600.131;19101 B09600.132;20825 B09600.133;19064 B09600.134;26030 B09600.135;26173 B09600.136;30326 B09600.137;19109 B09600.138;26164 B09600.139;26285 B09600.140;30522 B09600.141;20832 B09600.142;30334 B09600.143;30541 B09600.144;36827 B09600.145;32062 B09600.146;32217 B09600.147;32618 B09600.148;33169 B09600.149;32260 B09600.150;37017 B09600.151;37063 B09600.152;37179 B09600.153;32637 B09600.154;37072 B09600.155;37232 B09600.156;37368 B09600.157;33222 B09600.158;37185 B09600.159;37374 B09600.160;37479 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-570403) 33554432, degreeTerms% "08239 1;08244 -1;18088 -1;19056 -1;20039 -1;20825 -1;24660 -1;26030 -1;28143 -1;30326 -1;25740 -1;26164 -1;30419 -1;30522 -1;28185 -1;30334 -1;36781 -1;36827 -1;27616 -1;32217 -1;29706 -1;33169 -1;34920 -1;37017 -1;37106 -1;37179 -1;37044 -1;37072 -1;37290 -1;37368 -1;37122 -1;37185 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08244 B09600.129;18088 B09600.162;19056 B09600.131;20039 B09600.163;20825 B09600.133;24660 B09600.164;26030 B09600.135;28143 B09600.165;30326 B09600.137;25740 B09600.166;26164 B09600.139;30419 B09600.167;30522 B09600.141;28185 B09600.168;30334 B09600.143;36781 B09600.169;36827 B09600.145;27616 B09600.170;32217 B09600.147;29706 B09600.171;33169 B09600.149;34920 B09600.172;37017 B09600.151;37106 B09600.173;37179 B09600.153;37044 B09600.174;37072 B09600.155;37290 B09600.175;37368 B09600.157;37122 B09600.176;37185 B09600.159;37424 B09600.177;37479 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2599653) 67108864, degreeTerms% "08239 1;08243 -1;18454 -1;19101 -1;20039 -1;20825 -1;25748 -1;26173 -1;28143 -1;30326 -1;25840 -1;26285 -1;30419 -1;30522 -1;30426 -1;30541 -1;36781 -1;36827 -1;28460 -1;32618 -1;29706 -1;33169 -1;37039 -1;37063 -1;37106 -1;37179 -1;37207 -1;37232 -1;37290 -1;37368 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08243 B09600.129;18454 B09600.178;19101 B09600.132;20039 B09600.163;20825 B09600.133;25748 B09600.179;26173 B09600.136;28143 B09600.165;30326 B09600.137;25840 B09600.180;26285 B09600.140;30419 B09600.167;30522 B09600.141;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B09600.145;28460 B09600.182;32618 B09600.148;29706 B09600.171;33169 B09600.149;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B09600.153;37207 B09600.184;37232 B09600.156;37290 B09600.175;37368 B09600.157;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2170363) 33554432, degreeTerms% "08239 1;08242 -1;18110 -1;19064 -1;24660 -1;26030 -1;25748 -1;26173 -1;28143 -1;30326 -1;20062 -1;20832 -1;28185 -1;30334 -1;30426 -1;30541 -1;36781 -1;36827 -1;27630 -1;32260 -1;34920 -1;37017 -1;37039 -1;37063 -1;37106 -1;37179 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08242 B09600.129;18110 B09600.186;19064 B09600.134;24660 B09600.164;26030 B09600.135;25748 B09600.179;26173 B09600.136;28143 B09600.165;30326 B09600.137;20062 B09600.187;20832 B09600.142;28185 B09600.168;30334 B09600.143;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B09600.145;27630 B09600.202;32260 B09600.150;34920 B09600.172;37017 B09600.151;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B09600.153;29749 B09600.189;33222 B09600.158;37122 B09600.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2133205) 67108864, degreeTerms% "08239 1;08241 -1;18458 -1;19109 -1;25740 -1;26164 -1;25840 -1;26285 -1;30419 -1;30522 -1;20062 -1;20832 -1;28185 -1;30334 -1;30426 -1;30541 -1;36781 -1;36827 -1;28474 -1;32637 -1;37044 -1;37072 -1;37207 -1;37232 -1;37290 -1;37368 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08241 B09600.129;18458 B09600.190;19109 B09600.138;25740 B09600.166;26164 B09600.139;25840 B09600.180;26285 B09600.140;30419 B09600.167;30522 B09600.141;20062 B09600.187;20832 B09600.142;28185 B09600.168;30334 B09600.143;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B09600.145;28474 B09600.191;32637 B09600.154;37044 B09600.174;37072 B09600.155;37207 B09600.184;37232 B09600.156;37290 B09600.175;37368 B09600.157;29749 B09600.189;33222 B09600.158;37122 B09600.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1142243) 33554432, degreeTerms% "08239 1;08240 -1;25962 -1;32062 -1;27616 -1;32217 -1;28460 -1;32618 -1;29706 -1;33169 -1;27630 -1;32260 -1;34920 -1;37017 -1;37039 -1;37063 -1;37106 -1;37179 -1;28474 -1;32637 -1;37044 -1;37072 -1;37207 -1;37232 -1;37290 -1;37368 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08240 B09600.129;25962 B09600.192;32062 B09600.146;27616 B09600.170;32217 B09600.147;28460 B09600.182;32618 B09600.148;29706 B09600.171;33169 B09600.149;27630 B09600.202;32260 B09600.150;34920 B09600.172;37017 B09600.151;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B09600.153;28474 B09600.191;32637 B09600.154;37044 B09600.174;37072 B09600.155;37207 B09600.184;37232 B09600.156;37290 B09600.175;37368 B09600.157;29749 B09600.189;33222 B09600.158;37122 B09600.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-339267) 33554432, degreeTerms% "02587 1;02588 -1;08252 -1;09811 -1;10363 -1;11086 -1;09881 -1;13037 -1;13467 -1;13841 -1;10390 -1;13507 -1;14656 -1;14729 -1;11160 -1;13883 -1;14775 -1;15058 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02588 B09600.97;08252 B09600.98;09811 B09600.99;09881 B09600.100;13037 B09600.101;10363 B09600.102;11086 B09600.103;13467 B09600.104;13841 B09600.105;10390 B09600.203;13507 B09600.194;11160 B09600.108;13883 B09600.109;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.113"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (143895) 33554432, degreeTerms% "02587 1;02602 -1;05506 -1;09811 -1;07719 -1;11086 -1;07639 -1;13037 -1;10433 -1;13841 -1;09632 -1;13507 -1;12844 -1;14729 -1;10454 -1;13883 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02602 B09600.97;05506 B09600.114;07639 B09600.115;07719 B09600.116;10433 B09600.117;09632 B09600.205;10454 B09600.119;12844 B09600.120;13643 B09600.121;09811 B09600.99;13037 B09600.101;11086 B09600.103;13841 B09600.105;13507 B09600.194;13883 B09600.109;14729 B09600.111;15058 B09600.113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (157381) 16777216, degreeTerms% "02587 1;02593 -1;06343 -1;10363 -1;07719 -1;11086 -1;09646 -1;13467 -1;10433 -1;13841 -1;12529 -1;14656 -1;12844 -1;14729 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02593 B09600.97;06343 B09600.122;07719 B09600.116;09646 B09600.123;10433 B09600.117;12529 B09600.124;12844 B09600.120;12856 B09600.125;13643 B09600.121;10363 B09600.102;11086 B09600.103;13467 B09600.104;13841 B09600.105;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.113"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1897775) 67108864, degreeTerms% "02587 1;02597 -1;05527 -1;09881 -1;07639 -1;13037 -1;09646 -1;13467 -1;10433 -1;13841 -1;07745 -1;11160 -1;10454 -1;13883 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02597 B09600.97;05527 B09600.126;07639 B09600.115;09646 B09600.123;10433 B09600.117;07745 B09600.127;10454 B09600.119;12856 B09600.125;13643 B09600.121;09881 B09600.100;13037 B09600.101;13467 B09600.104;13841 B09600.105;11160 B09600.108;13883 B09600.109;14775 B09600.196;15058 B09600.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (517023) 67108864, degreeTerms% "02587 1;02590 -1;06357 -1;10390 -1;09632 -1;13507 -1;12529 -1;14656 -1;12844 -1;14729 -1;07745 -1;11160 -1;10454 -1;13883 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02590 B09600.97;06357 B09600.128;09632 B09600.205;07745 B09600.127;10454 B09600.119;12529 B09600.124;12844 B09600.120;12856 B09600.125;13643 B09600.121;10390 B09600.203;13507 B09600.194;11160 B09600.108;13883 B09600.109;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (142793) 16777216, degreeTerms% "08246 1;08252 -1;17682 -1;19057 -1;19105 -1;20826 -1;19065 -1;26031 -1;26177 -1;30327 -1;19113 -1;26168 -1;26291 -1;30525 -1;20833 -1;30335 -1;30544 -1;36832 -1;32058 -1;32212 -1;32615 -1;33163 -1;32235 -1;37021 -1;37069 -1;37180 -1;32625 -1;37077 -1;37239 -1;37369 -1;33189 -1;37186 -1;37375 -1;37480 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08252 B09600.129;17682 B09600.130;19057 B09600.131;19105 B09600.132;20826 B09600.133;19065 B09600.134;26031 B09600.135;26177 B09600.136;30327 B09600.137;19113 B09600.138;26168 B09600.139;26291 B09600.140;30525 B09600.141;20833 B09600.142;30335 B09600.143;30544 B09600.144;36832 B09600.145;32058 B09600.146;32212 B09600.147;32615 B09600.148;33163 B09600.149;32235 B09600.150;37021 B09600.151;37069 B09600.152;37180 B09600.153;32625 B09600.154;37077 B09600.155;37239 B09600.156;37369 B09600.157;33189 B09600.158;37186 B09600.159;37375 B09600.160;37480 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1268695) 67108864, degreeTerms% "08246 1;08251 -1;18084 -1;19057 -1;20034 -1;20826 -1;24649 -1;26031 -1;28136 -1;30327 -1;25744 -1;26168 -1;30421 -1;30525 -1;28151 -1;30335 -1;36786 -1;36832 -1;27611 -1;32212 -1;29701 -1;33163 -1;34907 -1;37021 -1;37098 -1;37180 -1;37049 -1;37077 -1;37291 -1;37369 -1;37113 -1;37186 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08251 B09600.129;18084 B09600.162;19057 B09600.131;20034 B09600.163;20826 B09600.133;24649 B09600.164;26031 B09600.135;28136 B09600.165;30327 B09600.137;25744 B09600.166;26168 B09600.139;30421 B09600.167;30525 B09600.141;28151 B09600.168;30335 B09600.143;36786 B09600.169;36832 B09600.145;27611 B09600.170;32212 B09600.147;29701 B09600.171;33163 B09600.149;34907 B09600.172;37021 B09600.151;37098 B09600.173;37180 B09600.153;37049 B09600.206;37077 B09600.155;37291 B09600.175;37369 B09600.157;37113 B09600.200;37186 B09600.159;37425 B09600.177;37480 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-838825) 33554432, degreeTerms% "08246 1;08250 -1;18455 -1;19105 -1;20034 -1;20826 -1;25752 -1;26177 -1;28136 -1;30327 -1;25846 -1;26291 -1;30421 -1;30525 -1;30428 -1;30544 -1;36786 -1;36832 -1;28458 -1;32615 -1;29701 -1;33163 -1;37038 -1;37069 -1;37098 -1;37180 -1;37214 -1;37239 -1;37291 -1;37369 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08250 B09600.129;18455 B09600.178;19105 B09600.132;20034 B09600.163;20826 B09600.133;25752 B09600.179;26177 B09600.136;28136 B09600.165;30327 B09600.137;25846 B09600.180;26291 B09600.140;30421 B09600.167;30525 B09600.141;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B09600.145;28458 B09600.182;32615 B09600.148;29701 B09600.171;33163 B09600.149;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B09600.153;37214 B09600.184;37239 B09600.156;37291 B09600.175;37369 B09600.157;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1705277) 67108864, degreeTerms% "08246 1;08249 -1;18094 -1;19065 -1;24649 -1;26031 -1;25752 -1;26177 -1;28136 -1;30327 -1;20044 -1;20833 -1;28151 -1;30335 -1;30428 -1;30544 -1;36786 -1;36832 -1;27618 -1;32235 -1;34907 -1;37021 -1;37038 -1;37069 -1;37098 -1;37180 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08249 B09600.129;18094 B09600.186;19065 B09600.134;24649 B09600.164;26031 B09600.135;25752 B09600.179;26177 B09600.136;28136 B09600.165;30327 B09600.137;20044 B09600.187;20833 B09600.142;28151 B09600.168;30335 B09600.143;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B09600.145;27618 B09600.202;32235 B09600.150;34907 B09600.172;37021 B09600.151;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B09600.153;29724 B09600.189;33189 B09600.158;37113 B09600.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2317131) 67108864, degreeTerms% "08246 1;08248 -1;18459 -1;19113 -1;25744 -1;26168 -1;25846 -1;26291 -1;30421 -1;30525 -1;20044 -1;20833 -1;28151 -1;30335 -1;30428 -1;30544 -1;36786 -1;36832 -1;28467 -1;32625 -1;37049 -1;37077 -1;37214 -1;37239 -1;37291 -1;37369 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08248 B09600.129;18459 B09600.190;19113 B09600.138;25744 B09600.166;26168 B09600.139;25846 B09600.180;26291 B09600.140;30421 B09600.167;30525 B09600.141;20044 B09600.187;20833 B09600.142;28151 B09600.168;30335 B09600.143;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B09600.145;28467 B09600.191;32625 B09600.154;37049 B09600.206;37077 B09600.155;37214 B09600.184;37239 B09600.156;37291 B09600.175;37369 B09600.157;29724 B09600.189;33189 B09600.158;37113 B09600.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2443115) 33554432, degreeTerms% "08246 1;08247 -1;25971 -1;32058 -1;27611 -1;32212 -1;28458 -1;32615 -1;29701 -1;33163 -1;27618 -1;32235 -1;34907 -1;37021 -1;37038 -1;37069 -1;37098 -1;37180 -1;28467 -1;32625 -1;37049 -1;37077 -1;37214 -1;37239 -1;37291 -1;37369 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08247 B09600.129;25971 B09600.192;32058 B09600.146;27611 B09600.170;32212 B09600.147;28458 B09600.182;32615 B09600.148;29701 B09600.171;33163 B09600.149;27618 B09600.202;32235 B09600.150;34907 B09600.172;37021 B09600.151;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B09600.153;28467 B09600.191;32625 B09600.154;37049 B09600.206;37077 B09600.155;37214 B09600.184;37239 B09600.156;37291 B09600.175;37369 B09600.157;29724 B09600.189;33189 B09600.158;37113 B09600.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (990407) 67108864, degreeTerms% "02642 1;02643 -1;08259 -1;09818 -1;10370 -1;11092 -1;10000 -1;13071 -1;13528 -1;13903 -1;10298 -1;13501 -1;14662 -1;14789 -1;11220 -1;13994 -1;14863 -1;15077 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02643 B09600.97;08259 B09600.98;09818 B09600.99;10000 B09600.100;13071 B09600.101;10370 B09600.102;11092 B09600.103;13528 B09600.104;13903 B09600.105;10298 B09600.106;13501 B09600.107;11220 B09600.108;13994 B09600.109;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B09600.113"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (45537) 4194304, degreeTerms% "02642 1;02657 -1;05548 -1;09818 -1;07758 -1;11092 -1;07656 -1;13071 -1;10538 -1;13903 -1;09626 -1;13501 -1;12888 -1;14789 -1;10636 -1;13994 -1;13730 -1;15077 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02657 B09600.97;05548 B09600.114;07656 B09600.115;07758 B09600.116;10538 B09600.117;09626 B09600.118;10636 B09600.119;12888 B09600.120;13730 B09600.121;09818 B09600.99;13071 B09600.101;11092 B09600.103;13903 B09600.105;13501 B09600.107;13994 B09600.109;14789 B09600.111;15077 B09600.113"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09712
end
