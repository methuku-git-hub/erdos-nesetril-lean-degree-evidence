module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07488
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import ENReplay.Keys.P017

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-16831) 16777216, degreeTerms% "06564 1;06566 -1;21886 -1;22309 -1;24254 -1;24393 -1;25815 -1;25943 -1;26686 -1;26951 -1;26189 -1;26355 -1;27032 -1;27162 -1;30551 -1;30612 -1;31053 -1;31126 -1;32241 -1;32307 -1;32743 -1;32821 -1;33196 -1;33274 -1;33864 -1;33919 -1;33408 -1;33486 -1;33964 -1;34015 -1;34091 -1;34182 -1;34273 -1;34378 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06566 B07488.0;21886 B07488.49;22309 B07488.50;24254 B07488.51;24393 B07488.52;25815 B07488.9;25943 B07488.116;26686 B07488.11;26951 B07488.12;26189 B07488.37;26355 B07488.38;27032 B07488.39;27162 B07488.40;30551 B07488.13;30612 B07488.14;31053 B07488.15;31126 B07488.16;32241 B07488.53;32307 B07488.54;32743 B07488.55;32821 B07488.56;33196 B07488.25;33274 B07488.26;33864 B07488.27;33919 B07488.28;33408 B07488.45;33486 B07488.46;33964 B07488.47;34015 B07488.48;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1485) 524288, degreeTerms% "06564 1;06565 -1;24730 -1;25206 -1;24961 -1;25418 -1;27739 -1;28400 -1;27901 -1;29068 -1;28499 -1;28620 -1;29161 -1;29305 -1;31431 -1;31494 -1;31796 -1;31871 -1;32241 -1;32307 -1;32743 -1;32821 -1;33196 -1;33274 -1;33864 -1;33919 -1;33408 -1;33486 -1;33964 -1;34015 -1;34091 -1;34182 -1;34273 -1;34378 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06565 B07488.0;24730 B07488.57;25206 B07488.58;24961 B07488.59;25418 B07488.60;27739 B07488.17;28400 B07488.18;27901 B07488.19;29068 B07488.20;28499 B07488.41;28620 B07488.42;29161 B07488.43;29305 B07488.44;31431 B07488.21;31494 B07488.22;31796 B07488.23;31871 B07488.24;32241 B07488.53;32307 B07488.54;32743 B07488.55;32821 B07488.56;33196 B07488.25;33274 B07488.26;33864 B07488.27;33919 B07488.28;33408 B07488.45;33486 B07488.46;33964 B07488.47;34015 B07488.48;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1280869) 33554432, degreeTerms% "06571 1;06577 -1;16604 -1;17378 -1;18699 -1;19702 -1;18773 -1;19787 -1;23051 -1;23400 -1;22306 -1;24392 -1;25942 -1;26950 -1;26356 -1;27164 -1;30613 -1;31127 -1;25207 -1;25419 -1;28401 -1;29069 -1;28622 -1;29307 -1;31495 -1;31872 -1;32308 -1;32822 -1;33275 -1;33920 -1;33488 -1;34017 -1;34183 -1;34379 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06577 B07488.0;16604 B07488.93;17378 B07488.94;18699 B07488.115;19702 B07488.4;18773 B07488.34;19787 B07488.36;23051 B07488.6;23400 B07488.8;22306 B07488.50;24392 B07488.52;25942 B07488.116;26950 B07488.12;26356 B07488.38;27164 B07488.40;30613 B07488.14;31127 B07488.16;25207 B07488.58;25419 B07488.60;28401 B07488.18;29069 B07488.20;28622 B07488.42;29307 B07488.44;31495 B07488.22;31872 B07488.24;32308 B07488.54;32822 B07488.56;33275 B07488.26;33920 B07488.28;33488 B07488.46;34017 B07488.48;34183 B07488.30;34379 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-231301) 16777216, degreeTerms% "06571 1;06576 -1;16997 -1;17378 -1;19490 -1;19702 -1;19581 -1;19787 -1;23307 -1;23400 -1;24253 -1;24392 -1;26685 -1;26950 -1;27033 -1;27164 -1;31054 -1;31127 -1;24967 -1;25419 -1;27908 -1;29069 -1;29163 -1;29307 -1;31797 -1;31872 -1;32744 -1;32822 -1;33865 -1;33920 -1;33966 -1;34017 -1;34274 -1;34379 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06576 B07488.0;16997 B07488.99;17378 B07488.94;19490 B07488.3;19702 B07488.4;19581 B07488.35;19787 B07488.36;23307 B07488.7;23400 B07488.8;24253 B07488.51;24392 B07488.52;26685 B07488.11;26950 B07488.12;27033 B07488.39;27164 B07488.40;31054 B07488.15;31127 B07488.16;24967 B07488.59;25419 B07488.60;27908 B07488.19;29069 B07488.20;29163 B07488.43;29307 B07488.44;31797 B07488.23;31872 B07488.24;32744 B07488.55;32822 B07488.56;33865 B07488.27;33920 B07488.28;33966 B07488.47;34017 B07488.48;34274 B07488.31;34379 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-421105) 33554432, degreeTerms% "06571 1;06575 -1;18428 -1;18699 -1;19490 -1;19702 -1;22784 -1;23051 -1;23307 -1;23400 -1;25814 -1;25942 -1;26685 -1;26950 -1;30552 -1;30613 -1;31054 -1;31127 -1;27741 -1;28401 -1;27908 -1;29069 -1;31432 -1;31495 -1;31797 -1;31872 -1;33197 -1;33275 -1;33865 -1;33920 -1;34092 -1;34183 -1;34274 -1;34379 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06575 B07488.0;18428 B07488.1;18699 B07488.115;19490 B07488.3;19702 B07488.4;22784 B07488.5;23051 B07488.6;23307 B07488.7;23400 B07488.8;25814 B07488.9;25942 B07488.116;26685 B07488.11;26950 B07488.12;30552 B07488.13;30613 B07488.14;31054 B07488.15;31127 B07488.16;27741 B07488.101;28401 B07488.18;27908 B07488.19;29069 B07488.20;31432 B07488.21;31495 B07488.22;31797 B07488.23;31872 B07488.24;33197 B07488.25;33275 B07488.26;33865 B07488.27;33920 B07488.28;34092 B07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2383357) 67108864, degreeTerms% "06571 1;06574 -1;18541 -1;18773 -1;19581 -1;19787 -1;22784 -1;23051 -1;23307 -1;23400 -1;26192 -1;26356 -1;27033 -1;27164 -1;30552 -1;30613 -1;31054 -1;31127 -1;28501 -1;28622 -1;29163 -1;29307 -1;31432 -1;31495 -1;31797 -1;31872 -1;33410 -1;33488 -1;33966 -1;34017 -1;34092 -1;34183 -1;34274 -1;34379 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06574 B07488.0;18541 B07488.33;18773 B07488.34;19581 B07488.35;19787 B07488.36;22784 B07488.5;23051 B07488.6;23307 B07488.7;23400 B07488.8;26192 B07488.37;26356 B07488.38;27033 B07488.39;27164 B07488.40;30552 B07488.13;30613 B07488.14;31054 B07488.15;31127 B07488.16;28501 B07488.41;28622 B07488.42;29163 B07488.43;29307 B07488.44;31432 B07488.21;31495 B07488.22;31797 B07488.23;31872 B07488.24;33410 B07488.45;33488 B07488.46;33966 B07488.47;34017 B07488.48;34092 B07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-680109) 67108864, degreeTerms% "06571 1;06573 -1;21883 -1;22306 -1;24253 -1;24392 -1;25814 -1;25942 -1;26685 -1;26950 -1;26192 -1;26356 -1;27033 -1;27164 -1;30552 -1;30613 -1;31054 -1;31127 -1;32242 -1;32308 -1;32744 -1;32822 -1;33197 -1;33275 -1;33865 -1;33920 -1;33410 -1;33488 -1;33966 -1;34017 -1;34092 -1;34183 -1;34274 -1;34379 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06573 B07488.0;21883 B07488.49;22306 B07488.50;24253 B07488.51;24392 B07488.52;25814 B07488.9;25942 B07488.116;26685 B07488.11;26950 B07488.12;26192 B07488.37;26356 B07488.38;27033 B07488.39;27164 B07488.40;30552 B07488.13;30613 B07488.14;31054 B07488.15;31127 B07488.16;32242 B07488.53;32308 B07488.54;32744 B07488.55;32822 B07488.56;33197 B07488.25;33275 B07488.26;33865 B07488.27;33920 B07488.28;33410 B07488.45;33488 B07488.46;33966 B07488.47;34017 B07488.48;34092 B07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2295257) 67108864, degreeTerms% "06571 1;06572 -1;24736 -1;25207 -1;24967 -1;25419 -1;27741 -1;28401 -1;27908 -1;29069 -1;28501 -1;28622 -1;29163 -1;29307 -1;31432 -1;31495 -1;31797 -1;31872 -1;32242 -1;32308 -1;32744 -1;32822 -1;33197 -1;33275 -1;33865 -1;33920 -1;33410 -1;33488 -1;33966 -1;34017 -1;34092 -1;34183 -1;34274 -1;34379 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06572 B07488.0;24736 B07488.57;25207 B07488.58;24967 B07488.59;25419 B07488.60;27741 B07488.101;28401 B07488.18;27908 B07488.19;29069 B07488.20;28501 B07488.41;28622 B07488.42;29163 B07488.43;29307 B07488.44;31432 B07488.21;31495 B07488.22;31797 B07488.23;31872 B07488.24;32242 B07488.53;32308 B07488.54;32744 B07488.55;32822 B07488.56;33197 B07488.25;33275 B07488.26;33865 B07488.27;33920 B07488.28;33410 B07488.45;33488 B07488.46;33966 B07488.47;34017 B07488.48;34092 B07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3934809) 67108864, degreeTerms% "06578 1;06584 -1;16605 -1;17379 -1;18698 -1;19704 -1;18774 -1;19788 -1;23052 -1;23402 -1;22310 -1;24394 -1;25943 -1;26953 -1;26359 -1;27167 -1;30614 -1;31128 -1;25209 -1;25421 -1;28404 -1;29072 -1;28625 -1;29310 -1;31499 -1;31876 -1;32309 -1;32823 -1;33276 -1;33921 -1;33489 -1;34018 -1;34184 -1;34380 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06584 B07488.0;16605 B07488.93;17379 B07488.94;18698 B07488.2;19704 B07488.4;18774 B07488.34;19788 B07488.36;23052 B07488.6;23402 B07488.8;22310 B07488.50;24394 B07488.52;25943 B07488.10;26953 B07488.12;26359 B07488.38;27167 B07488.40;30614 B07488.14;31128 B07488.16;25209 B07488.58;25421 B07488.60;28404 B07488.18;29072 B07488.20;28625 B07488.42;29310 B07488.44;31499 B07488.22;31876 B07488.24;32309 B07488.54;32823 B07488.56;33276 B07488.26;33921 B07488.28;33489 B07488.46;34018 B07488.48;34184 B07488.30;34380 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3894801) 67108864, degreeTerms% "06578 1;06583 -1;17012 -1;17379 -1;19491 -1;19704 -1;19582 -1;19788 -1;23308 -1;23402 -1;24255 -1;24394 -1;26688 -1;26953 -1;27035 -1;27167 -1;31058 -1;31128 -1;24978 -1;25421 -1;27922 -1;29072 -1;29166 -1;29310 -1;31801 -1;31876 -1;32745 -1;32823 -1;33866 -1;33921 -1;33967 -1;34018 -1;34275 -1;34380 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06583 B07488.0;17012 B07488.99;17379 B07488.94;19491 B07488.3;19704 B07488.4;19582 B07488.35;19788 B07488.36;23308 B07488.7;23402 B07488.8;24255 B07488.117;24394 B07488.52;26688 B07488.11;26953 B07488.12;27035 B07488.39;27167 B07488.40;31058 B07488.15;31128 B07488.16;24978 B07488.59;25421 B07488.60;27922 B07488.19;29072 B07488.20;29166 B07488.43;29310 B07488.44;31801 B07488.23;31876 B07488.24;32745 B07488.55;32823 B07488.56;33866 B07488.27;33921 B07488.28;33967 B07488.47;34018 B07488.48;34275 B07488.31;34380 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (475805) 16777216, degreeTerms% "06578 1;06582 -1;18422 -1;18698 -1;19491 -1;19704 -1;22785 -1;23052 -1;23308 -1;23402 -1;25813 -1;25943 -1;26688 -1;26953 -1;30556 -1;30614 -1;31058 -1;31128 -1;27751 -1;28404 -1;27922 -1;29072 -1;31436 -1;31499 -1;31801 -1;31876 -1;33198 -1;33276 -1;33866 -1;33921 -1;34093 -1;34184 -1;34275 -1;34380 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06582 B07488.0;18422 B07488.100;18698 B07488.2;19491 B07488.3;19704 B07488.4;22785 B07488.5;23052 B07488.6;23308 B07488.7;23402 B07488.8;25813 B07488.9;25943 B07488.10;26688 B07488.11;26953 B07488.12;30556 B07488.13;30614 B07488.14;31058 B07488.15;31128 B07488.16;27751 B07488.17;28404 B07488.18;27922 B07488.19;29072 B07488.20;31436 B07488.21;31499 B07488.22;31801 B07488.23;31876 B07488.24;33198 B07488.25;33276 B07488.26;33866 B07488.27;33921 B07488.28;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-851253) 33554432, degreeTerms% "06578 1;06581 -1;18538 -1;18774 -1;19582 -1;19788 -1;22785 -1;23052 -1;23308 -1;23402 -1;26191 -1;26359 -1;27035 -1;27167 -1;30556 -1;30614 -1;31058 -1;31128 -1;28504 -1;28625 -1;29166 -1;29310 -1;31436 -1;31499 -1;31801 -1;31876 -1;33411 -1;33489 -1;33967 -1;34018 -1;34093 -1;34184 -1;34275 -1;34380 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06581 B07488.0;18538 B07488.33;18774 B07488.34;19582 B07488.35;19788 B07488.36;22785 B07488.5;23052 B07488.6;23308 B07488.7;23402 B07488.8;26191 B07488.37;26359 B07488.38;27035 B07488.39;27167 B07488.40;30556 B07488.13;30614 B07488.14;31058 B07488.15;31128 B07488.16;28504 B07488.41;28625 B07488.42;29166 B07488.43;29310 B07488.44;31436 B07488.21;31499 B07488.22;31801 B07488.23;31876 B07488.24;33411 B07488.45;33489 B07488.46;33967 B07488.47;34018 B07488.48;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (331655) 67108864, degreeTerms% "06578 1;06580 -1;21887 -1;22310 -1;24255 -1;24394 -1;25813 -1;25943 -1;26688 -1;26953 -1;26191 -1;26359 -1;27035 -1;27167 -1;30556 -1;30614 -1;31058 -1;31128 -1;32243 -1;32309 -1;32745 -1;32823 -1;33198 -1;33276 -1;33866 -1;33921 -1;33411 -1;33489 -1;33967 -1;34018 -1;34093 -1;34184 -1;34275 -1;34380 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06580 B07488.0;21887 B07488.49;22310 B07488.50;24255 B07488.117;24394 B07488.52;25813 B07488.9;25943 B07488.10;26688 B07488.11;26953 B07488.12;26191 B07488.37;26359 B07488.38;27035 B07488.39;27167 B07488.40;30556 B07488.13;30614 B07488.14;31058 B07488.15;31128 B07488.16;32243 B07488.53;32309 B07488.54;32745 B07488.55;32823 B07488.56;33198 B07488.25;33276 B07488.26;33866 B07488.27;33921 B07488.28;33411 B07488.45;33489 B07488.46;33967 B07488.47;34018 B07488.48;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (312363) 33554432, degreeTerms% "06578 1;06579 -1;24745 -1;25209 -1;24978 -1;25421 -1;27751 -1;28404 -1;27922 -1;29072 -1;28504 -1;28625 -1;29166 -1;29310 -1;31436 -1;31499 -1;31801 -1;31876 -1;32243 -1;32309 -1;32745 -1;32823 -1;33198 -1;33276 -1;33866 -1;33921 -1;33411 -1;33489 -1;33967 -1;34018 -1;34093 -1;34184 -1;34275 -1;34380 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06579 B07488.0;24745 B07488.57;25209 B07488.58;24978 B07488.59;25421 B07488.60;27751 B07488.17;28404 B07488.18;27922 B07488.19;29072 B07488.20;28504 B07488.41;28625 B07488.42;29166 B07488.43;29310 B07488.44;31436 B07488.21;31499 B07488.22;31801 B07488.23;31876 B07488.24;32243 B07488.53;32309 B07488.54;32745 B07488.55;32823 B07488.56;33198 B07488.25;33276 B07488.26;33866 B07488.27;33921 B07488.28;33411 B07488.45;33489 B07488.46;33967 B07488.47;34018 B07488.48;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-78587) 16777216, degreeTerms% "02791 1;02794 -1;06591 -1;07915 -1;10219 -1;10730 -1;10662 -1;11345 -1;13666 -1;14107 -1;12590 -1;13142 -1;13626 -1;14054 -1;14785 -1;14959 -1;15129 -1;15291 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02794 B07488.61;06591 B07488.62;07915 B07488.63;10219 B07488.102;10730 B07488.65;12590 B07488.66;13142 B07488.67;13626 B07488.103;14054 B07488.119;10662 B07488.70;11345 B07488.71;13666 B07488.72;14107 B07488.73;14785 B07488.74;14959 B07488.75;15129 B07488.76;15291 B07488.77"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-382381) 67108864, degreeTerms% "02791 1;02803 -1;05690 -1;07915 -1;07870 -1;10730 -1;10115 -1;11345 -1;13193 -1;14107 -1;10054 -1;13142 -1;11258 -1;14054 -1;14601 -1;14959 -1;14882 -1;15291 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02803 B07488.61;05690 B07488.78;07870 B07488.79;07915 B07488.63;10730 B07488.65;10054 B07488.80;11258 B07488.120;13142 B07488.67;14054 B07488.119;10115 B07488.107;13193 B07488.83;11345 B07488.71;14107 B07488.73;14601 B07488.84;14882 B07488.85;14959 B07488.75;15291 B07488.77"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-919275) 67108864, degreeTerms% "02791 1;02798 -1;06407 -1;10219 -1;07870 -1;10730 -1;12648 -1;13666 -1;13193 -1;14107 -1;10414 -1;13626 -1;11258 -1;14054 -1;14685 -1;15129 -1;14882 -1;15291 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02798 B07488.61;06407 B07488.86;07870 B07488.79;10219 B07488.102;10730 B07488.65;10414 B07488.87;11258 B07488.120;13626 B07488.103;14054 B07488.119;12648 B07488.104;13193 B07488.83;13666 B07488.72;14107 B07488.73;14685 B07488.89;14882 B07488.85;15129 B07488.76;15291 B07488.77"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-123297) 33554432, degreeTerms% "02791 1;02792 -1;08842 -1;10662 -1;10115 -1;11345 -1;12648 -1;13666 -1;13193 -1;14107 -1;13601 -1;14785 -1;14601 -1;14959 -1;14685 -1;15129 -1;14882 -1;15291 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02792 B07488.61;08842 B07488.90;10115 B07488.107;12648 B07488.104;13193 B07488.83;10662 B07488.70;11345 B07488.71;13666 B07488.72;14107 B07488.73;13601 B07488.91;14601 B07488.84;14685 B07488.89;14882 B07488.85;14785 B07488.74;14959 B07488.75;15129 B07488.76;15291 B07488.77"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1575939) 67108864, degreeTerms% "02791 1;02793 -1;08806 -1;12590 -1;10054 -1;13142 -1;10414 -1;13626 -1;11258 -1;14054 -1;13601 -1;14785 -1;14601 -1;14959 -1;14685 -1;15129 -1;14882 -1;15291 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02793 B07488.61;08806 B07488.92;10054 B07488.80;10414 B07488.87;11258 B07488.120;12590 B07488.66;13142 B07488.67;13626 B07488.103;14054 B07488.119;13601 B07488.91;14601 B07488.84;14685 B07488.89;14882 B07488.85;14785 B07488.74;14959 B07488.75;15129 B07488.76;15291 B07488.77"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8977) 1048576, degreeTerms% "06585 1;06591 -1;16606 -1;17380 -1;18700 -1;19705 -1;18781 -1;19793 -1;23055 -1;23403 -1;22320 -1;24396 -1;25945 -1;26955 -1;26372 -1;27181 -1;30615 -1;31134 -1;25223 -1;25398 -1;28412 -1;29046 -1;28639 -1;29332 -1;31500 -1;31882 -1;32321 -1;32842 -1;33295 -1;33922 -1;33512 -1;34019 -1;34185 -1;34381 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06591 B07488.0;16606 B07488.93;17380 B07488.94;18700 B07488.115;19705 B07488.4;18781 B07488.34;19793 B07488.36;23055 B07488.6;23403 B07488.8;22320 B07488.50;24396 B07488.52;25945 B07488.116;26955 B07488.12;26372 B07488.38;27181 B07488.40;30615 B07488.14;31134 B07488.16;25223 B07488.58;25398 B07488.95;28412 B07488.18;29046 B07488.96;28639 B07488.42;29332 B07488.44;31500 B07488.22;31882 B07488.24;32321 B07488.54;32842 B07488.56;33295 B07488.26;33922 B07488.28;33512 B07488.46;34019 B07488.121;34185 B07488.30;34381 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-226315) 33554432, degreeTerms% "06585 1;06590 -1;16978 -1;17380 -1;19492 -1;19705 -1;19590 -1;19793 -1;23310 -1;23403 -1;24256 -1;24396 -1;26690 -1;26955 -1;27043 -1;27181 -1;31067 -1;31134 -1;24941 -1;25398 -1;27879 -1;29046 -1;29188 -1;29332 -1;31819 -1;31882 -1;32764 -1;32842 -1;33867 -1;33922 -1;33968 -1;34019 -1;34276 -1;34381 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06590 B07488.0;16978 B07488.99;17380 B07488.94;19492 B07488.3;19705 B07488.4;19590 B07488.35;19793 B07488.36;23310 B07488.7;23403 B07488.8;24256 B07488.117;24396 B07488.52;26690 B07488.11;26955 B07488.12;27043 B07488.118;27181 B07488.40;31067 B07488.15;31134 B07488.16;24941 B07488.59;25398 B07488.95;27879 B07488.19;29046 B07488.96;29188 B07488.43;29332 B07488.44;31819 B07488.23;31882 B07488.24;32764 B07488.55;32842 B07488.56;33867 B07488.27;33922 B07488.28;33968 B07488.122;34019 B07488.121;34276 B07488.31;34381 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-523727) 67108864, degreeTerms% "06585 1;06589 -1;18411 -1;18700 -1;19492 -1;19705 -1;22788 -1;23055 -1;23310 -1;23403 -1;25817 -1;25945 -1;26690 -1;26955 -1;30557 -1;30615 -1;31067 -1;31134 -1;27726 -1;28412 -1;27879 -1;29046 -1;31445 -1;31500 -1;31819 -1;31882 -1;33217 -1;33295 -1;33867 -1;33922 -1;34094 -1;34185 -1;34276 -1;34381 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06589 B07488.0;18411 B07488.100;18700 B07488.115;19492 B07488.3;19705 B07488.4;22788 B07488.5;23055 B07488.6;23310 B07488.7;23403 B07488.8;25817 B07488.9;25945 B07488.116;26690 B07488.11;26955 B07488.12;30557 B07488.13;30615 B07488.14;31067 B07488.15;31134 B07488.16;27726 B07488.101;28412 B07488.18;27879 B07488.19;29046 B07488.96;31445 B07488.21;31500 B07488.22;31819 B07488.23;31882 B07488.24;33217 B07488.25;33295 B07488.26;33867 B07488.27;33922 B07488.28;34094 B07488.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-177925) 33554432, degreeTerms% "06585 1;06588 -1;18554 -1;18781 -1;19590 -1;19793 -1;22788 -1;23055 -1;23310 -1;23403 -1;26213 -1;26372 -1;27043 -1;27181 -1;30557 -1;30615 -1;31067 -1;31134 -1;28518 -1;28639 -1;29188 -1;29332 -1;31445 -1;31500 -1;31819 -1;31882 -1;33434 -1;33512 -1;33968 -1;34019 -1;34094 -1;34185 -1;34276 -1;34381 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06588 B07488.0;18554 B07488.33;18781 B07488.34;19590 B07488.35;19793 B07488.36;22788 B07488.5;23055 B07488.6;23310 B07488.7;23403 B07488.8;26213 B07488.37;26372 B07488.38;27043 B07488.118;27181 B07488.40;30557 B07488.13;30615 B07488.14;31067 B07488.15;31134 B07488.16;28518 B07488.41;28639 B07488.42;29188 B07488.43;29332 B07488.44;31445 B07488.21;31500 B07488.22;31819 B07488.23;31882 B07488.24;33434 B07488.45;33512 B07488.46;33968 B07488.122;34019 B07488.121;34094 B07488.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7863) 33554432, degreeTerms% "06585 1;06587 -1;21897 -1;22320 -1;24256 -1;24396 -1;25817 -1;25945 -1;26690 -1;26955 -1;26213 -1;26372 -1;27043 -1;27181 -1;30557 -1;30615 -1;31067 -1;31134 -1;32255 -1;32321 -1;32764 -1;32842 -1;33217 -1;33295 -1;33867 -1;33922 -1;33434 -1;33512 -1;33968 -1;34019 -1;34094 -1;34185 -1;34276 -1;34381 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06587 B07488.0;21897 B07488.49;22320 B07488.50;24256 B07488.117;24396 B07488.52;25817 B07488.9;25945 B07488.116;26690 B07488.11;26955 B07488.12;26213 B07488.37;26372 B07488.38;27043 B07488.118;27181 B07488.40;30557 B07488.13;30615 B07488.14;31067 B07488.15;31134 B07488.16;32255 B07488.53;32321 B07488.54;32764 B07488.55;32842 B07488.56;33217 B07488.25;33295 B07488.26;33867 B07488.27;33922 B07488.28;33434 B07488.45;33512 B07488.46;33968 B07488.122;34019 B07488.121;34094 B07488.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1379945) 67108864, degreeTerms% "06585 1;06586 -1;24720 -1;25223 -1;24941 -1;25398 -1;27726 -1;28412 -1;27879 -1;29046 -1;28518 -1;28639 -1;29188 -1;29332 -1;31445 -1;31500 -1;31819 -1;31882 -1;32255 -1;32321 -1;32764 -1;32842 -1;33217 -1;33295 -1;33867 -1;33922 -1;33434 -1;33512 -1;33968 -1;34019 -1;34094 -1;34185 -1;34276 -1;34381 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06586 B07488.0;24720 B07488.57;25223 B07488.58;24941 B07488.59;25398 B07488.95;27726 B07488.101;28412 B07488.18;27879 B07488.19;29046 B07488.96;28518 B07488.41;28639 B07488.42;29188 B07488.43;29332 B07488.44;31445 B07488.21;31500 B07488.22;31819 B07488.23;31882 B07488.24;32255 B07488.53;32321 B07488.54;32764 B07488.55;32842 B07488.56;33217 B07488.25;33295 B07488.26;33867 B07488.27;33922 B07488.28;33434 B07488.45;33512 B07488.46;33968 B07488.122;34019 B07488.121;34094 B07488.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-618869) 16777216, degreeTerms% "02846 1;02849 -1;06598 -1;07921 -1;10237 -1;10756 -1;10634 -1;11312 -1;13673 -1;14120 -1;12611 -1;13161 -1;13646 -1;14073 -1;14732 -1;14965 -1;15148 -1;15310 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02849 B07488.61;06598 B07488.62;07921 B07488.63;10237 B07488.102;10756 B07488.65;12611 B07488.66;13161 B07488.67;13646 B07488.103;14073 B07488.119;10634 B07488.70;11312 B07488.71;13673 B07488.72;14120 B07488.73;14732 B07488.74;14965 B07488.75;15148 B07488.76;15310 B07488.77"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-34701) 16777216, degreeTerms% "02846 1;02858 -1;05709 -1;07921 -1;07889 -1;10756 -1;10067 -1;11312 -1;13200 -1;14120 -1;10080 -1;13161 -1;11277 -1;14073 -1;14611 -1;14965 -1;14908 -1;15310 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02858 B07488.61;05709 B07488.78;07889 B07488.79;07921 B07488.63;10756 B07488.65;10080 B07488.80;11277 B07488.120;13161 B07488.67;14073 B07488.119;10067 B07488.107;13200 B07488.83;11312 B07488.71;14120 B07488.73;14611 B07488.84;14908 B07488.85;14965 B07488.75;15310 B07488.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (81289) 67108864, degreeTerms% "02846 1;02853 -1;06449 -1;10237 -1;07889 -1;10756 -1;12655 -1;13673 -1;13200 -1;14120 -1;10456 -1;13646 -1;11277 -1;14073 -1;14704 -1;15148 -1;14908 -1;15310 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02853 B07488.61;06449 B07488.86;07889 B07488.79;10237 B07488.102;10756 B07488.65;10456 B07488.87;11277 B07488.120;13646 B07488.103;14073 B07488.119;12655 B07488.88;13200 B07488.83;13673 B07488.72;14120 B07488.73;14704 B07488.105;14908 B07488.85;15148 B07488.76;15310 B07488.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (75519) 16777216, degreeTerms% "02846 1;02847 -1;08688 -1;10634 -1;10067 -1;11312 -1;12655 -1;13673 -1;13200 -1;14120 -1;13508 -1;14732 -1;14611 -1;14965 -1;14704 -1;15148 -1;14908 -1;15310 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02847 B07488.61;08688 B07488.90;10067 B07488.107;12655 B07488.88;13200 B07488.83;10634 B07488.70;11312 B07488.71;13673 B07488.72;14120 B07488.73;13508 B07488.123;14611 B07488.84;14704 B07488.105;14908 B07488.85;14732 B07488.74;14965 B07488.75;15148 B07488.76;15310 B07488.77"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5012911) 67108864, degreeTerms% "02846 1;02848 -1;08820 -1;12611 -1;10080 -1;13161 -1;10456 -1;13646 -1;11277 -1;14073 -1;13508 -1;14732 -1;14611 -1;14965 -1;14704 -1;15148 -1;14908 -1;15310 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02848 B07488.61;08820 B07488.92;10080 B07488.80;10456 B07488.87;11277 B07488.120;12611 B07488.66;13161 B07488.67;13646 B07488.103;14073 B07488.119;13508 B07488.123;14611 B07488.84;14704 B07488.105;14908 B07488.85;14732 B07488.74;14965 B07488.75;15148 B07488.76;15310 B07488.77"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-409863) 33554432, degreeTerms% "06592 1;06598 -1;16607 -1;17381 -1;18701 -1;19707 -1;18777 -1;19790 -1;23056 -1;23405 -1;22321 -1;24398 -1;25947 -1;26958 -1;26363 -1;27176 -1;30616 -1;31135 -1;25224 -1;25400 -1;28413 -1;29048 -1;28634 -1;29327 -1;31501 -1;31883 -1;32322 -1;32843 -1;33296 -1;33923 -1;33509 -1;34020 -1;34186 -1;34382 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06598 B07488.0;16607 B07488.93;17381 B07488.94;18701 B07488.115;19707 B07488.4;18777 B07488.34;19790 B07488.36;23056 B07488.6;23405 B07488.8;22321 B07488.50;24398 B07488.52;25947 B07488.116;26958 B07488.12;26363 B07488.38;27176 B07488.40;30616 B07488.14;31135 B07488.16;25224 B07488.58;25400 B07488.95;28413 B07488.18;29048 B07488.96;28634 B07488.42;29327 B07488.44;31501 B07488.22;31883 B07488.24;32322 B07488.54;32843 B07488.56;33296 B07488.26;33923 B07488.28;33509 B07488.46;34020 B07488.48;34186 B07488.30;34382 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (565575) 67108864, degreeTerms% "06592 1;06597 -1;16979 -1;17381 -1;19493 -1;19707 -1;19585 -1;19790 -1;23311 -1;23405 -1;24259 -1;24398 -1;26693 -1;26958 -1;27039 -1;27176 -1;31068 -1;31135 -1;24943 -1;25400 -1;27881 -1;29048 -1;29183 -1;29327 -1;31820 -1;31883 -1;32765 -1;32843 -1;33868 -1;33923 -1;33969 -1;34020 -1;34277 -1;34382 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06597 B07488.0;16979 B07488.99;17381 B07488.94;19493 B07488.3;19707 B07488.4;19585 B07488.35;19790 B07488.36;23311 B07488.7;23405 B07488.8;24259 B07488.117;24398 B07488.52;26693 B07488.11;26958 B07488.12;27039 B07488.39;27176 B07488.40;31068 B07488.15;31135 B07488.16;24943 B07488.59;25400 B07488.95;27881 B07488.19;29048 B07488.96;29183 B07488.43;29327 B07488.44;31820 B07488.23;31883 B07488.24;32765 B07488.55;32843 B07488.56;33868 B07488.27;33923 B07488.28;33969 B07488.47;34020 B07488.48;34277 B07488.31;34382 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (59351) 67108864, degreeTerms% "06592 1;06596 -1;18418 -1;18701 -1;19493 -1;19707 -1;22789 -1;23056 -1;23311 -1;23405 -1;25821 -1;25947 -1;26693 -1;26958 -1;30558 -1;30616 -1;31068 -1;31135 -1;27729 -1;28413 -1;27881 -1;29048 -1;31446 -1;31501 -1;31820 -1;31883 -1;33218 -1;33296 -1;33868 -1;33923 -1;34095 -1;34186 -1;34277 -1;34382 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06596 B07488.0;18418 B07488.100;18701 B07488.115;19493 B07488.3;19707 B07488.4;22789 B07488.5;23056 B07488.6;23311 B07488.7;23405 B07488.8;25821 B07488.9;25947 B07488.116;26693 B07488.11;26958 B07488.12;30558 B07488.13;30616 B07488.14;31068 B07488.15;31135 B07488.16;27729 B07488.101;28413 B07488.18;27881 B07488.19;29048 B07488.96;31446 B07488.21;31501 B07488.22;31820 B07488.23;31883 B07488.24;33218 B07488.25;33296 B07488.26;33868 B07488.27;33923 B07488.28;34095 B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-94383) 67108864, degreeTerms% "06592 1;06595 -1;18545 -1;18777 -1;19585 -1;19790 -1;22789 -1;23056 -1;23311 -1;23405 -1;26199 -1;26363 -1;27039 -1;27176 -1;30558 -1;30616 -1;31068 -1;31135 -1;28513 -1;28634 -1;29183 -1;29327 -1;31446 -1;31501 -1;31820 -1;31883 -1;33431 -1;33509 -1;33969 -1;34020 -1;34095 -1;34186 -1;34277 -1;34382 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06595 B07488.0;18545 B07488.33;18777 B07488.34;19585 B07488.35;19790 B07488.36;22789 B07488.5;23056 B07488.6;23311 B07488.7;23405 B07488.8;26199 B07488.37;26363 B07488.38;27039 B07488.39;27176 B07488.40;30558 B07488.13;30616 B07488.14;31068 B07488.15;31135 B07488.16;28513 B07488.41;28634 B07488.42;29183 B07488.43;29327 B07488.44;31446 B07488.21;31501 B07488.22;31820 B07488.23;31883 B07488.24;33431 B07488.45;33509 B07488.46;33969 B07488.47;34020 B07488.48;34095 B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2107689) 67108864, degreeTerms% "06592 1;06594 -1;21898 -1;22321 -1;24259 -1;24398 -1;25821 -1;25947 -1;26693 -1;26958 -1;26199 -1;26363 -1;27039 -1;27176 -1;30558 -1;30616 -1;31068 -1;31135 -1;32256 -1;32322 -1;32765 -1;32843 -1;33218 -1;33296 -1;33868 -1;33923 -1;33431 -1;33509 -1;33969 -1;34020 -1;34095 -1;34186 -1;34277 -1;34382 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06594 B07488.0;21898 B07488.49;22321 B07488.50;24259 B07488.117;24398 B07488.52;25821 B07488.9;25947 B07488.116;26693 B07488.11;26958 B07488.12;26199 B07488.37;26363 B07488.38;27039 B07488.39;27176 B07488.40;30558 B07488.13;30616 B07488.14;31068 B07488.15;31135 B07488.16;32256 B07488.53;32322 B07488.54;32765 B07488.55;32843 B07488.56;33218 B07488.25;33296 B07488.26;33868 B07488.27;33923 B07488.28;33431 B07488.45;33509 B07488.46;33969 B07488.47;34020 B07488.48;34095 B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (406595) 67108864, degreeTerms% "06592 1;06593 -1;24721 -1;25224 -1;24943 -1;25400 -1;27729 -1;28413 -1;27881 -1;29048 -1;28513 -1;28634 -1;29183 -1;29327 -1;31446 -1;31501 -1;31820 -1;31883 -1;32256 -1;32322 -1;32765 -1;32843 -1;33218 -1;33296 -1;33868 -1;33923 -1;33431 -1;33509 -1;33969 -1;34020 -1;34095 -1;34186 -1;34277 -1;34382 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06593 B07488.0;24721 B07488.57;25224 B07488.58;24943 B07488.59;25400 B07488.95;27729 B07488.101;28413 B07488.18;27881 B07488.19;29048 B07488.96;28513 B07488.41;28634 B07488.42;29183 B07488.43;29327 B07488.44;31446 B07488.21;31501 B07488.22;31820 B07488.23;31883 B07488.24;32256 B07488.53;32322 B07488.54;32765 B07488.55;32843 B07488.56;33218 B07488.25;33296 B07488.26;33868 B07488.27;33923 B07488.28;33431 B07488.45;33509 B07488.46;33969 B07488.47;34020 B07488.48;34095 B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (216251) 67108864, degreeTerms% "02825 1;02828 -1;06605 -1;07928 -1;10230 -1;10749 -1;10669 -1;11358 -1;13680 -1;14127 -1;12604 -1;13155 -1;13639 -1;14067 -1;14792 -1;14971 -1;15141 -1;15303 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02828 B07488.61;06605 B07488.62;07928 B07488.63;10230 B07488.102;10749 B07488.65;12604 B07488.66;13155 B07488.67;13639 B07488.103;14067 B07488.119;10669 B07488.70;11358 B07488.71;13680 B07488.72;14127 B07488.73;14792 B07488.74;14971 B07488.75;15141 B07488.76;15303 B07488.77"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-526235) 67108864, degreeTerms% "02825 1;02837 -1;05702 -1;07928 -1;07882 -1;10749 -1;10121 -1;11358 -1;13206 -1;14127 -1;10060 -1;13155 -1;11264 -1;14067 -1;14606 -1;14971 -1;14894 -1;15303 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02837 B07488.61;05702 B07488.78;07882 B07488.79;07928 B07488.63;10749 B07488.65;10060 B07488.80;11264 B07488.120;13155 B07488.67;14067 B07488.119;10121 B07488.107;13206 B07488.83;11358 B07488.71;14127 B07488.73;14606 B07488.124;14894 B07488.85;14971 B07488.75;15303 B07488.77"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-485985) 67108864, degreeTerms% "02825 1;02832 -1;06442 -1;10230 -1;07882 -1;10749 -1;12662 -1;13680 -1;13206 -1;14127 -1;10442 -1;13639 -1;11264 -1;14067 -1;14690 -1;15141 -1;14894 -1;15303 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02832 B07488.61;06442 B07488.86;07882 B07488.79;10230 B07488.102;10749 B07488.65;10442 B07488.87;11264 B07488.120;13639 B07488.103;14067 B07488.119;12662 B07488.88;13206 B07488.83;13680 B07488.72;14127 B07488.73;14690 B07488.105;14894 B07488.85;15141 B07488.76;15303 B07488.77"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-645435) 67108864, degreeTerms% "02825 1;02826 -1;08849 -1;10669 -1;10121 -1;11358 -1;12662 -1;13680 -1;13206 -1;14127 -1;13500 -1;14792 -1;14606 -1;14971 -1;14690 -1;15141 -1;14894 -1;15303 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02826 B07488.61;08849 B07488.90;10121 B07488.107;12662 B07488.88;13206 B07488.83;10669 B07488.70;11358 B07488.71;13680 B07488.72;14127 B07488.73;13500 B07488.91;14606 B07488.124;14690 B07488.105;14894 B07488.85;14792 B07488.74;14971 B07488.75;15141 B07488.76;15303 B07488.77"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-545459) 67108864, degreeTerms% "02825 1;02827 -1;08680 -1;12604 -1;10060 -1;13155 -1;10442 -1;13639 -1;11264 -1;14067 -1;13500 -1;14792 -1;14606 -1;14971 -1;14690 -1;15141 -1;14894 -1;15303 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02827 B07488.61;08680 B07488.92;10060 B07488.80;10442 B07488.87;11264 B07488.120;12604 B07488.66;13155 B07488.67;13639 B07488.103;14067 B07488.119;13500 B07488.91;14606 B07488.124;14690 B07488.105;14894 B07488.85;14792 B07488.74;14971 B07488.75;15141 B07488.76;15303 B07488.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-188967) 16777216, degreeTerms% "06599 1;06605 -1;16608 -1;17382 -1;18702 -1;19708 -1;18782 -1;19795 -1;23057 -1;23406 -1;22313 -1;24397 -1;25946 -1;26957 -1;26368 -1;27182 -1;30617 -1;31136 -1;25225 -1;25401 -1;28414 -1;29049 -1;28640 -1;29333 -1;31502 -1;31884 -1;32323 -1;32844 -1;33297 -1;33924 -1;33513 -1;34021 -1;34187 -1;34383 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06605 B07488.0;16608 B07488.93;17382 B07488.94;18702 B07488.115;19708 B07488.4;18782 B07488.34;19795 B07488.36;23057 B07488.6;23406 B07488.8;22313 B07488.50;24397 B07488.52;25946 B07488.116;26957 B07488.12;26368 B07488.38;27182 B07488.40;30617 B07488.14;31136 B07488.16;25225 B07488.58;25401 B07488.95;28414 B07488.18;29049 B07488.96;28640 B07488.42;29333 B07488.44;31502 B07488.22;31884 B07488.24;32323 B07488.54;32844 B07488.56;33297 B07488.26;33924 B07488.28;33513 B07488.46;34021 B07488.121;34187 B07488.30;34383 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-255867) 16777216, degreeTerms% "06599 1;06604 -1;16980 -1;17382 -1;19494 -1;19708 -1;19592 -1;19795 -1;23312 -1;23406 -1;24257 -1;24397 -1;26692 -1;26957 -1;27044 -1;27182 -1;31069 -1;31136 -1;24944 -1;25401 -1;27882 -1;29049 -1;29189 -1;29333 -1;31821 -1;31884 -1;32766 -1;32844 -1;33869 -1;33924 -1;33970 -1;34021 -1;34278 -1;34383 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06604 B07488.0;16980 B07488.99;17382 B07488.94;19494 B07488.3;19708 B07488.4;19592 B07488.35;19795 B07488.36;23312 B07488.7;23406 B07488.8;24257 B07488.117;24397 B07488.52;26692 B07488.11;26957 B07488.12;27044 B07488.39;27182 B07488.40;31069 B07488.15;31136 B07488.16;24944 B07488.59;25401 B07488.95;27882 B07488.19;29049 B07488.96;29189 B07488.43;29333 B07488.44;31821 B07488.23;31884 B07488.24;32766 B07488.55;32844 B07488.56;33869 B07488.27;33924 B07488.28;33970 B07488.122;34021 B07488.121;34278 B07488.31;34383 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-186927) 33554432, degreeTerms% "06599 1;06603 -1;18417 -1;18702 -1;19494 -1;19708 -1;22790 -1;23057 -1;23312 -1;23406 -1;25820 -1;25946 -1;26692 -1;26957 -1;30559 -1;30617 -1;31069 -1;31136 -1;27728 -1;28414 -1;27882 -1;29049 -1;31447 -1;31502 -1;31821 -1;31884 -1;33219 -1;33297 -1;33869 -1;33924 -1;34096 -1;34187 -1;34278 -1;34383 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06603 B07488.0;18417 B07488.100;18702 B07488.115;19494 B07488.3;19708 B07488.4;22790 B07488.5;23057 B07488.6;23312 B07488.7;23406 B07488.8;25820 B07488.9;25946 B07488.116;26692 B07488.11;26957 B07488.12;30559 B07488.13;30617 B07488.14;31069 B07488.15;31136 B07488.16;27728 B07488.101;28414 B07488.18;27882 B07488.19;29049 B07488.96;31447 B07488.21;31502 B07488.22;31821 B07488.23;31884 B07488.24;33219 B07488.25;33297 B07488.26;33869 B07488.27;33924 B07488.28;34096 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-769559) 67108864, degreeTerms% "06599 1;06602 -1;18555 -1;18782 -1;19592 -1;19795 -1;22790 -1;23057 -1;23312 -1;23406 -1;26211 -1;26368 -1;27044 -1;27182 -1;30559 -1;30617 -1;31069 -1;31136 -1;28519 -1;28640 -1;29189 -1;29333 -1;31447 -1;31502 -1;31821 -1;31884 -1;33435 -1;33513 -1;33970 -1;34021 -1;34096 -1;34187 -1;34278 -1;34383 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06602 B07488.0;18555 B07488.33;18782 B07488.34;19592 B07488.35;19795 B07488.36;22790 B07488.5;23057 B07488.6;23312 B07488.7;23406 B07488.8;26211 B07488.37;26368 B07488.38;27044 B07488.39;27182 B07488.40;30559 B07488.13;30617 B07488.14;31069 B07488.15;31136 B07488.16;28519 B07488.41;28640 B07488.42;29189 B07488.43;29333 B07488.44;31447 B07488.21;31502 B07488.22;31821 B07488.23;31884 B07488.24;33435 B07488.45;33513 B07488.46;33970 B07488.122;34021 B07488.121;34096 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-244839) 67108864, degreeTerms% "06599 1;06601 -1;21890 -1;22313 -1;24257 -1;24397 -1;25820 -1;25946 -1;26692 -1;26957 -1;26211 -1;26368 -1;27044 -1;27182 -1;30559 -1;30617 -1;31069 -1;31136 -1;32257 -1;32323 -1;32766 -1;32844 -1;33219 -1;33297 -1;33869 -1;33924 -1;33435 -1;33513 -1;33970 -1;34021 -1;34096 -1;34187 -1;34278 -1;34383 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06601 B07488.0;21890 B07488.49;22313 B07488.50;24257 B07488.117;24397 B07488.52;25820 B07488.9;25946 B07488.116;26692 B07488.11;26957 B07488.12;26211 B07488.37;26368 B07488.38;27044 B07488.39;27182 B07488.40;30559 B07488.13;30617 B07488.14;31069 B07488.15;31136 B07488.16;32257 B07488.53;32323 B07488.54;32766 B07488.55;32844 B07488.56;33219 B07488.25;33297 B07488.26;33869 B07488.27;33924 B07488.28;33435 B07488.45;33513 B07488.46;33970 B07488.122;34021 B07488.121;34096 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-925013) 67108864, degreeTerms% "06599 1;06600 -1;24722 -1;25225 -1;24944 -1;25401 -1;27728 -1;28414 -1;27882 -1;29049 -1;28519 -1;28640 -1;29189 -1;29333 -1;31447 -1;31502 -1;31821 -1;31884 -1;32257 -1;32323 -1;32766 -1;32844 -1;33219 -1;33297 -1;33869 -1;33924 -1;33435 -1;33513 -1;33970 -1;34021 -1;34096 -1;34187 -1;34278 -1;34383 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06600 B07488.0;24722 B07488.57;25225 B07488.58;24944 B07488.59;25401 B07488.95;27728 B07488.101;28414 B07488.18;27882 B07488.19;29049 B07488.96;28519 B07488.41;28640 B07488.42;29189 B07488.43;29333 B07488.44;31447 B07488.21;31502 B07488.22;31821 B07488.23;31884 B07488.24;32257 B07488.53;32323 B07488.54;32766 B07488.55;32844 B07488.56;33219 B07488.25;33297 B07488.26;33869 B07488.27;33924 B07488.28;33435 B07488.45;33513 B07488.46;33970 B07488.122;34021 B07488.121;34096 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-946211) 33554432, degreeTerms% "02888 1;02891 -1;06612 -1;07947 -1;10237 -1;10777 -1;10676 -1;11386 -1;13713 -1;14162 -1;12625 -1;13173 -1;13646 -1;14086 -1;14824 -1;15013 -1;15186 -1;15348 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02891 B07488.61;06612 B07488.62;07947 B07488.63;10237 B07488.64;10777 B07488.65;12625 B07488.66;13173 B07488.67;13646 B07488.68;14086 B07488.119;10676 B07488.70;11386 B07488.71;13713 B07488.72;14162 B07488.73;14824 B07488.74;15013 B07488.75;15186 B07488.76;15348 B07488.77"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-119573) 67108864, degreeTerms% "02888 1;02900 -1;05730 -1;07947 -1;07902 -1;10777 -1;10128 -1;11386 -1;13225 -1;14162 -1;10094 -1;13173 -1;11290 -1;14086 -1;14616 -1;15013 -1;14929 -1;15348 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02900 B07488.61;05730 B07488.78;07902 B07488.79;07947 B07488.63;10777 B07488.65;10094 B07488.80;11290 B07488.120;13173 B07488.67;14086 B07488.119;10128 B07488.107;13225 B07488.83;11386 B07488.71;14162 B07488.73;14616 B07488.84;14929 B07488.85;15013 B07488.75;15348 B07488.77"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-191303) 33554432, degreeTerms% "02888 1;02895 -1;06421 -1;10237 -1;07902 -1;10777 -1;12596 -1;13713 -1;13225 -1;14162 -1;10435 -1;13646 -1;11290 -1;14086 -1;14696 -1;15186 -1;14929 -1;15348 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02895 B07488.61;06421 B07488.86;07902 B07488.79;10237 B07488.64;10777 B07488.65;10435 B07488.87;11290 B07488.120;13646 B07488.68;14086 B07488.119;12596 B07488.104;13225 B07488.83;13713 B07488.72;14162 B07488.73;14696 B07488.89;14929 B07488.85;15186 B07488.76;15348 B07488.77"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-826745) 67108864, degreeTerms% "02888 1;02889 -1;08737 -1;10676 -1;10128 -1;11386 -1;12596 -1;13713 -1;13225 -1;14162 -1;13555 -1;14824 -1;14616 -1;15013 -1;14696 -1;15186 -1;14929 -1;15348 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02889 B07488.61;08737 B07488.90;10128 B07488.107;12596 B07488.104;13225 B07488.83;10676 B07488.70;11386 B07488.71;13713 B07488.72;14162 B07488.73;13555 B07488.123;14616 B07488.84;14696 B07488.89;14929 B07488.85;14824 B07488.74;15013 B07488.75;15186 B07488.76;15348 B07488.77"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4096203) 67108864, degreeTerms% "02888 1;02890 -1;08834 -1;12625 -1;10094 -1;13173 -1;10435 -1;13646 -1;11290 -1;14086 -1;13555 -1;14824 -1;14616 -1;15013 -1;14696 -1;15186 -1;14929 -1;15348 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02890 B07488.61;08834 B07488.92;10094 B07488.80;10435 B07488.87;11290 B07488.120;12625 B07488.66;13173 B07488.67;13646 B07488.68;14086 B07488.119;13555 B07488.123;14616 B07488.84;14696 B07488.89;14929 B07488.85;14824 B07488.74;15013 B07488.75;15186 B07488.76;15348 B07488.77"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-593911) 33554432, degreeTerms% "06606 1;06612 -1;16609 -1;17383 -1;18701 -1;19710 -1;18783 -1;19796 -1;23058 -1;23408 -1;22322 -1;24399 -1;25947 -1;26960 -1;26374 -1;27185 -1;30621 -1;31140 -1;25227 -1;25406 -1;28417 -1;29055 -1;28643 -1;29336 -1;31506 -1;31888 -1;32324 -1;32845 -1;33298 -1;33925 -1;33514 -1;34022 -1;34188 -1;34384 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06612 B07488.0;16609 B07488.93;17383 B07488.94;18701 B07488.2;19710 B07488.4;18783 B07488.34;19796 B07488.36;23058 B07488.6;23408 B07488.8;22322 B07488.50;24399 B07488.52;25947 B07488.10;26960 B07488.12;26374 B07488.38;27185 B07488.40;30621 B07488.14;31140 B07488.16;25227 B07488.58;25406 B07488.95;28417 B07488.18;29055 B07488.96;28643 B07488.42;29336 B07488.44;31506 B07488.22;31888 B07488.24;32324 B07488.54;32845 B07488.56;33298 B07488.26;33925 B07488.28;33514 B07488.46;34022 B07488.121;34188 B07488.30;34384 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-51849) 4194304, degreeTerms% "06606 1;06611 -1;16985 -1;17383 -1;19495 -1;19710 -1;19593 -1;19796 -1;23313 -1;23408 -1;24260 -1;24399 -1;26695 -1;26960 -1;27047 -1;27185 -1;31073 -1;31140 -1;24948 -1;25406 -1;27887 -1;29055 -1;29192 -1;29336 -1;31825 -1;31888 -1;32767 -1;32845 -1;33870 -1;33925 -1;33971 -1;34022 -1;34279 -1;34384 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06611 B07488.0;16985 B07488.99;17383 B07488.94;19495 B07488.3;19710 B07488.4;19593 B07488.35;19796 B07488.36;23313 B07488.7;23408 B07488.8;24260 B07488.117;24399 B07488.52;26695 B07488.11;26960 B07488.12;27047 B07488.118;27185 B07488.40;31073 B07488.15;31140 B07488.16;24948 B07488.59;25406 B07488.95;27887 B07488.19;29055 B07488.96;29192 B07488.43;29336 B07488.44;31825 B07488.23;31888 B07488.24;32767 B07488.55;32845 B07488.56;33870 B07488.27;33925 B07488.28;33971 B07488.122;34022 B07488.121;34279 B07488.31;34384 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-127127) 8388608, degreeTerms% "06606 1;06610 -1;18412 -1;18701 -1;19495 -1;19710 -1;22791 -1;23058 -1;23313 -1;23408 -1;25819 -1;25947 -1;26695 -1;26960 -1;30563 -1;30621 -1;31073 -1;31140 -1;27732 -1;28417 -1;27887 -1;29055 -1;31451 -1;31506 -1;31825 -1;31888 -1;33220 -1;33298 -1;33870 -1;33925 -1;34097 -1;34188 -1;34279 -1;34384 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06610 B07488.0;18412 B07488.100;18701 B07488.2;19495 B07488.3;19710 B07488.4;22791 B07488.5;23058 B07488.6;23313 B07488.7;23408 B07488.8;25819 B07488.9;25947 B07488.10;26695 B07488.11;26960 B07488.12;30563 B07488.13;30621 B07488.14;31073 B07488.15;31140 B07488.16;27732 B07488.101;28417 B07488.18;27887 B07488.19;29055 B07488.96;31451 B07488.21;31506 B07488.22;31825 B07488.23;31888 B07488.24;33220 B07488.25;33298 B07488.26;33870 B07488.27;33925 B07488.28;34097 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-659469) 67108864, degreeTerms% "06606 1;06609 -1;18549 -1;18783 -1;19593 -1;19796 -1;22791 -1;23058 -1;23313 -1;23408 -1;26208 -1;26374 -1;27047 -1;27185 -1;30563 -1;30621 -1;31073 -1;31140 -1;28522 -1;28643 -1;29192 -1;29336 -1;31451 -1;31506 -1;31825 -1;31888 -1;33436 -1;33514 -1;33971 -1;34022 -1;34097 -1;34188 -1;34279 -1;34384 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06609 B07488.0;18549 B07488.33;18783 B07488.34;19593 B07488.35;19796 B07488.36;22791 B07488.5;23058 B07488.6;23313 B07488.7;23408 B07488.8;26208 B07488.37;26374 B07488.38;27047 B07488.118;27185 B07488.40;30563 B07488.13;30621 B07488.14;31073 B07488.15;31140 B07488.16;28522 B07488.41;28643 B07488.42;29192 B07488.43;29336 B07488.44;31451 B07488.21;31506 B07488.22;31825 B07488.23;31888 B07488.24;33436 B07488.45;33514 B07488.46;33971 B07488.122;34022 B07488.121;34097 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-953205) 67108864, degreeTerms% "06606 1;06608 -1;21899 -1;22322 -1;24260 -1;24399 -1;25819 -1;25947 -1;26695 -1;26960 -1;26208 -1;26374 -1;27047 -1;27185 -1;30563 -1;30621 -1;31073 -1;31140 -1;32258 -1;32324 -1;32767 -1;32845 -1;33220 -1;33298 -1;33870 -1;33925 -1;33436 -1;33514 -1;33971 -1;34022 -1;34097 -1;34188 -1;34279 -1;34384 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06608 B07488.0;21899 B07488.49;22322 B07488.50;24260 B07488.117;24399 B07488.52;25819 B07488.9;25947 B07488.10;26695 B07488.11;26960 B07488.12;26208 B07488.37;26374 B07488.38;27047 B07488.118;27185 B07488.40;30563 B07488.13;30621 B07488.14;31073 B07488.15;31140 B07488.16;32258 B07488.53;32324 B07488.54;32767 B07488.55;32845 B07488.56;33220 B07488.25;33298 B07488.26;33870 B07488.27;33925 B07488.28;33436 B07488.45;33514 B07488.46;33971 B07488.122;34022 B07488.121;34097 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1067333) 33554432, degreeTerms% "06606 1;06607 -1;24727 -1;25227 -1;24948 -1;25406 -1;27732 -1;28417 -1;27887 -1;29055 -1;28522 -1;28643 -1;29192 -1;29336 -1;31451 -1;31506 -1;31825 -1;31888 -1;32258 -1;32324 -1;32767 -1;32845 -1;33220 -1;33298 -1;33870 -1;33925 -1;33436 -1;33514 -1;33971 -1;34022 -1;34097 -1;34188 -1;34279 -1;34384 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06607 B07488.0;24727 B07488.57;25227 B07488.58;24948 B07488.59;25406 B07488.95;27732 B07488.101;28417 B07488.18;27887 B07488.19;29055 B07488.96;28522 B07488.41;28643 B07488.42;29192 B07488.43;29336 B07488.44;31451 B07488.21;31506 B07488.22;31825 B07488.23;31888 B07488.24;32258 B07488.53;32324 B07488.54;32767 B07488.55;32845 B07488.56;33220 B07488.25;33298 B07488.26;33870 B07488.27;33925 B07488.28;33436 B07488.45;33514 B07488.46;33971 B07488.122;34022 B07488.121;34097 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-101009) 8388608, degreeTerms% "02934 1;02938 -1;06619 -1;07953 -1;10252 -1;10830 -1;10627 -1;11305 -1;13727 -1;14175 -1;12714 -1;13291 -1;13773 -1;14212 -1;14725 -1;14960 -1;15201 -1;15363 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02938 B07488.61;06619 B07488.86;07953 B07488.79;10252 B07488.102;10830 B07488.65;10627 B07488.87;11305 B07488.81;13727 B07488.103;14175 B07488.69;12714 B07488.88;13291 B07488.83;13773 B07488.72;14212 B07488.125;14725 B07488.105;14960 B07488.85;15201 B07488.76;15363 B07488.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-294147) 67108864, degreeTerms% "02934 1;02943 -1;05745 -1;07953 -1;07985 -1;10830 -1;10055 -1;11305 -1;13238 -1;14175 -1;10141 -1;13291 -1;11397 -1;14212 -1;14602 -1;14960 -1;15018 -1;15363 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02943 B07488.61;05745 B07488.78;07953 B07488.79;07985 B07488.63;10830 B07488.65;10055 B07488.106;11305 B07488.81;13238 B07488.67;14175 B07488.69;10141 B07488.107;13291 B07488.83;11397 B07488.126;14212 B07488.125;14602 B07488.108;14960 B07488.85;15018 B07488.109;15363 B07488.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-634009) 67108864, degreeTerms% "02934 1;02937 -1;06638 -1;10252 -1;07985 -1;10830 -1;12676 -1;13727 -1;13238 -1;14175 -1;10687 -1;13773 -1;11397 -1;14212 -1;14828 -1;15201 -1;15018 -1;15363 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02937 B07488.61;06638 B07488.62;07985 B07488.63;10252 B07488.102;10830 B07488.65;12676 B07488.66;13238 B07488.67;13727 B07488.103;14175 B07488.69;10687 B07488.70;11397 B07488.126;13773 B07488.72;14212 B07488.125;14828 B07488.74;15018 B07488.109;15201 B07488.76;15363 B07488.77"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1136577) 67108864, degreeTerms% "02934 1;02936 -1;08660 -1;10627 -1;10055 -1;11305 -1;12676 -1;13727 -1;13238 -1;14175 -1;13461 -1;14725 -1;14602 -1;14960 -1;14828 -1;15201 -1;15018 -1;15363 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02936 B07488.61;08660 B07488.92;10055 B07488.106;10627 B07488.87;11305 B07488.81;12676 B07488.66;13238 B07488.67;13727 B07488.103;14175 B07488.69;13461 B07488.91;14602 B07488.108;14725 B07488.105;14960 B07488.85;14828 B07488.74;15018 B07488.109;15201 B07488.76;15363 B07488.77"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-442873) 67108864, degreeTerms% "02934 1;02935 -1;08869 -1;12714 -1;10141 -1;13291 -1;10687 -1;13773 -1;11397 -1;14212 -1;13461 -1;14725 -1;14602 -1;14960 -1;14828 -1;15201 -1;15018 -1;15363 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02935 B07488.61;08869 B07488.90;10141 B07488.107;12714 B07488.88;13291 B07488.83;10687 B07488.70;11397 B07488.126;13773 B07488.72;14212 B07488.125;13461 B07488.91;14602 B07488.108;14725 B07488.105;14960 B07488.85;14828 B07488.74;15018 B07488.109;15201 B07488.76;15363 B07488.77"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1562361) 67108864, degreeTerms% "06613 1;06619 -1;16610 -1;17384 -1;18703 -1;19716 -1;18776 -1;19789 -1;23061 -1;23410 -1;22323 -1;24406 -1;25954 -1;26973 -1;26361 -1;27175 -1;30622 -1;31141 -1;25228 -1;25416 -1;28418 -1;29066 -1;28633 -1;29326 -1;31507 -1;31889 -1;32325 -1;32846 -1;33299 -1;33926 -1;33508 -1;34019 -1;34189 -1;34385 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06619 B07488.0;16610 B07488.93;17384 B07488.94;18703 B07488.115;19716 B07488.4;18776 B07488.34;19789 B07488.36;23061 B07488.6;23410 B07488.8;22323 B07488.50;24406 B07488.52;25954 B07488.116;26973 B07488.12;26361 B07488.38;27175 B07488.40;30622 B07488.14;31141 B07488.16;25228 B07488.58;25416 B07488.95;28418 B07488.18;29066 B07488.96;28633 B07488.42;29326 B07488.44;31507 B07488.22;31889 B07488.24;32325 B07488.54;32846 B07488.56;33299 B07488.26;33926 B07488.28;33508 B07488.46;34019 B07488.48;34189 B07488.30;34385 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07600
end
