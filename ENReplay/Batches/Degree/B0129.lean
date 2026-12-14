module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1688985) 33554432, degreeTerms% "00474 1;00475 -1;01419 -1;01705 -1;02623 -1;03104 -1;02775 -1;03229 -1;03219 -1;03606 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00475 B08256.0;01419 B08256.1;02623 B08256.2;02775 B08256.3;03219 B08256.4;01705 B08256.5;03104 B08256.6;03229 B08256.7;03606 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1049661) 67108864, degreeTerms% "00474 1;00486 -1;01278 -1;02559 -1;02623 -1;03104 -1;01698 -1;03095 -1;03219 -1;03606 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00486 B08256.0;01278 B08256.9;01698 B08256.10;02559 B08256.11;03095 B08256.12;02623 B08256.2;03219 B08256.4;03104 B08256.6;03606 B08256.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10588305) 67108864, degreeTerms% "00474 1;00482 -1;01415 -1;02635 -1;02775 -1;03229 -1;01698 -1;03095 -1;03219 -1;03606 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00482 B08256.0;01415 B08256.13;01698 B08256.10;02635 B08256.14;03095 B08256.12;02775 B08256.3;03219 B08256.4;03229 B08256.7;03606 B08256.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-364139) 67108864, degreeTerms% "01273 1;01288 -1;04069 -1;04319 -1;07249 -1;07784 -1;05491 -1;06656 -1;09856 -1;10475 -1;05540 -1;06711 -1;09905 -1;10531 -1;08338 -1;09218 -1;10996 -1;11422 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01288 B08256.9;04069 B08256.15;04319 B08256.16;05491 B08256.17;06656 B08256.18;05540 B08256.19;06711 B08256.20;08338 B08256.21;09218 B08256.22;07249 B08256.23;07784 B08256.24;09856 B08256.25;10475 B08256.26;09905 B08256.27;10531 B08256.28;10996 B08256.29;11422 B08256.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-59021) 4194304, degreeTerms% "01273 1;01283 -1;04210 -1;04319 -1;07597 -1;07784 -1;06208 -1;06656 -1;10277 -1;10475 -1;06257 -1;06711 -1;10308 -1;10531 -1;09089 -1;09218 -1;11197 -1;11422 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01283 B08256.9;04210 B08256.31;04319 B08256.16;06208 B08256.32;06656 B08256.18;06257 B08256.33;06711 B08256.20;09089 B08256.34;09218 B08256.22;07597 B08256.35;07784 B08256.24;10277 B08256.36;10475 B08256.26;10308 B08256.37;10531 B08256.28;11197 B08256.38;11422 B08256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2147709) 67108864, degreeTerms% "01273 1;01274 -1;07041 -1;07249 -1;07597 -1;07784 -1;09745 -1;09856 -1;10277 -1;10475 -1;09759 -1;09905 -1;10308 -1;10531 -1;10930 -1;10996 -1;11197 -1;11422 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01274 B08256.9;07041 B08256.39;07249 B08256.23;07597 B08256.35;07784 B08256.24;09745 B08256.40;09856 B08256.25;10277 B08256.36;10475 B08256.26;09759 B08256.41;09905 B08256.27;10308 B08256.37;10531 B08256.28;10930 B08256.42;10996 B08256.29;11197 B08256.38;11422 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (909739) 33554432, degreeTerms% "01273 1;01279 -1;04991 -1;05491 -1;06208 -1;06656 -1;09745 -1;09856 -1;10277 -1;10475 -1;07409 -1;08338 -1;09089 -1;09218 -1;10930 -1;10996 -1;11197 -1;11422 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01279 B08256.9;04991 B08256.43;05491 B08256.17;06208 B08256.32;06656 B08256.18;07409 B08256.44;08338 B08256.21;09089 B08256.34;09218 B08256.22;09745 B08256.40;09856 B08256.25;10277 B08256.36;10475 B08256.26;10930 B08256.42;10996 B08256.29;11197 B08256.38;11422 B08256.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (863153) 16777216, degreeTerms% "01273 1;01276 -1;05013 -1;05540 -1;06257 -1;06711 -1;09759 -1;09905 -1;10308 -1;10531 -1;07409 -1;08338 -1;09089 -1;09218 -1;10930 -1;10996 -1;11197 -1;11422 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01276 B08256.9;05013 B08256.45;05540 B08256.19;06257 B08256.33;06711 B08256.20;07409 B08256.44;08338 B08256.21;09089 B08256.34;09218 B08256.22;09759 B08256.41;09905 B08256.27;10308 B08256.37;10531 B08256.28;10930 B08256.42;10996 B08256.29;11197 B08256.38;11422 B08256.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (399897) 8388608, degreeTerms% "07037 1;07043 -1;16778 -1;17456 -1;18953 -1;20046 -1;19895 -1;20218 -1;23533 -1;23704 -1;24480 -1;25062 -1;26006 -1;28154 -1;27610 -1;28664 -1;32229 -1;32729 -1;24495 -1;25070 -1;26012 -1;28162 -1;27619 -1;28681 -1;32237 -1;32738 -1;28074 -1;34729 -1;30313 -1;34896 -1;34916 -1;34994 -1;35036 -1;35129 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07043 B08256.46;16778 B08256.47;17456 B08256.48;18953 B08256.49;20046 B08256.50;19895 B08256.51;20218 B08256.52;23533 B08256.53;23704 B08256.54;24480 B08256.55;25062 B08256.56;26006 B08256.57;28154 B08256.58;27610 B08256.59;28664 B08256.60;32229 B08256.61;32729 B08256.62;24495 B08256.63;25070 B08256.64;26012 B08256.65;28162 B08256.66;27619 B08256.67;28681 B08256.68;32237 B08256.69;32738 B08256.70;28074 B08256.71;34729 B08256.72;30313 B08256.73;34896 B08256.74;34916 B08256.75;34994 B08256.76;35036 B08256.77;35129 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6213573) 67108864, degreeTerms% "07037 1;07042 -1;17028 -1;17456 -1;18984 -1;20046 -1;20109 -1;20218 -1;23655 -1;23704 -1;24701 -1;25062 -1;26100 -1;28154 -1;28433 -1;28664 -1;32597 -1;32729 -1;24705 -1;25070 -1;26105 -1;28162 -1;28450 -1;28681 -1;32606 -1;32738 -1;30413 -1;34729 -1;30515 -1;34896 -1;34952 -1;34994 -1;35078 -1;35129 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07042 B08256.46;17028 B08256.79;17456 B08256.48;18984 B08256.80;20046 B08256.50;20109 B08256.81;20218 B08256.52;23655 B08256.82;23704 B08256.54;24701 B08256.83;25062 B08256.56;26100 B08256.84;28154 B08256.58;28433 B08256.85;28664 B08256.60;32597 B08256.86;32729 B08256.62;24705 B08256.87;25070 B08256.64;26105 B08256.88;28162 B08256.66;28450 B08256.89;28681 B08256.68;32606 B08256.90;32738 B08256.70;30413 B08256.91;34729 B08256.72;30515 B08256.92;34896 B08256.74;34952 B08256.93;34994 B08256.76;35078 B08256.94;35129 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1485) 131072, degreeTerms% "07037 1;07041 -1;17661 -1;18953 -1;18984 -1;20046 -1;23487 -1;23533 -1;23655 -1;23704 -1;19038 -1;26006 -1;26100 -1;28154 -1;32137 -1;32229 -1;32597 -1;32729 -1;19050 -1;26012 -1;26105 -1;28162 -1;32142 -1;32237 -1;32606 -1;32738 -1;20815 -1;30313 -1;30515 -1;34896 -1;33095 -1;35036 -1;35078 -1;35129 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07041 B08256.46;17661 B08256.95;18953 B08256.49;18984 B08256.80;20046 B08256.50;23487 B08256.96;23533 B08256.53;23655 B08256.82;23704 B08256.54;19038 B08256.97;26006 B08256.57;26100 B08256.84;28154 B08256.58;32137 B08256.98;32229 B08256.61;32597 B08256.86;32729 B08256.62;19050 B08256.99;26012 B08256.65;26105 B08256.88;28162 B08256.66;32142 B08256.100;32237 B08256.69;32606 B08256.90;32738 B08256.70;20815 B08256.101;30313 B08256.73;30515 B08256.92;34896 B08256.74;33095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2335151) 67108864, degreeTerms% "07037 1;07040 -1;18929 -1;19895 -1;20109 -1;20218 -1;23487 -1;23533 -1;23655 -1;23704 -1;27444 -1;27610 -1;28433 -1;28664 -1;32137 -1;32229 -1;32597 -1;32729 -1;27449 -1;27619 -1;28450 -1;28681 -1;32142 -1;32237 -1;32606 -1;32738 -1;29660 -1;34916 -1;34952 -1;34994 -1;33095 -1;35036 -1;35078 -1;35129 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07040 B08256.46;18929 B08256.103;19895 B08256.51;20109 B08256.81;20218 B08256.52;23487 B08256.96;23533 B08256.53;23655 B08256.82;23704 B08256.54;27444 B08256.104;27610 B08256.59;28433 B08256.85;28664 B08256.60;32137 B08256.98;32229 B08256.61;32597 B08256.86;32729 B08256.62;27449 B08256.105;27619 B08256.67;28450 B08256.89;28681 B08256.68;32142 B08256.100;32237 B08256.69;32606 B08256.90;32738 B08256.70;29660 B08256.106;34916 B08256.75;34952 B08256.93;34994 B08256.76;33095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2516887) 33554432, degreeTerms% "07037 1;07039 -1;18055 -1;24480 -1;24701 -1;25062 -1;19038 -1;26006 -1;26100 -1;28154 -1;27444 -1;27610 -1;28433 -1;28664 -1;32137 -1;32229 -1;32597 -1;32729 -1;19998 -1;28074 -1;30413 -1;34729 -1;20815 -1;30313 -1;30515 -1;34896 -1;29660 -1;34916 -1;34952 -1;34994 -1;33095 -1;35036 -1;35078 -1;35129 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07039 B08256.46;18055 B08256.107;24480 B08256.55;24701 B08256.83;25062 B08256.56;19038 B08256.97;26006 B08256.57;26100 B08256.84;28154 B08256.58;27444 B08256.104;27610 B08256.59;28433 B08256.85;28664 B08256.60;32137 B08256.98;32229 B08256.61;32597 B08256.86;32729 B08256.62;19998 B08256.108;28074 B08256.71;30413 B08256.91;34729 B08256.72;20815 B08256.101;30313 B08256.73;30515 B08256.92;34896 B08256.74;29660 B08256.106;34916 B08256.75;34952 B08256.93;34994 B08256.76;33095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (151951) 16777216, degreeTerms% "07037 1;07038 -1;18080 -1;24495 -1;24705 -1;25070 -1;19050 -1;26012 -1;26105 -1;28162 -1;27449 -1;27619 -1;28450 -1;28681 -1;32142 -1;32237 -1;32606 -1;32738 -1;19998 -1;28074 -1;30413 -1;34729 -1;20815 -1;30313 -1;30515 -1;34896 -1;29660 -1;34916 -1;34952 -1;34994 -1;33095 -1;35036 -1;35078 -1;35129 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07038 B08256.46;18080 B08256.109;24495 B08256.63;24705 B08256.87;25070 B08256.64;19050 B08256.99;26012 B08256.65;26105 B08256.88;28162 B08256.66;27449 B08256.105;27619 B08256.67;28450 B08256.89;28681 B08256.68;32142 B08256.100;32237 B08256.69;32606 B08256.90;32738 B08256.70;19998 B08256.108;28074 B08256.71;30413 B08256.91;34729 B08256.72;20815 B08256.101;30313 B08256.73;30515 B08256.92;34896 B08256.74;29660 B08256.106;34916 B08256.75;34952 B08256.93;34994 B08256.76;33095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6449983) 67108864, degreeTerms% "00502 1;00509 -1;01304 -1;01721 -1;02580 -2;03141 -2;03153 -1;03623 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00509 B08256.0;01304 B08256.9;01721 B08256.10;02580 B08256.11;03141 B08256.12;02580 B08256.2;03141 B08256.4;03153 B08256.6;03623 B08256.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4908375) 67108864, degreeTerms% "00502 1;00506 -1;01437 -1;01721 -1;02699 -2;03141 -2;03235 -1;03623 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00506 B08256.0;01437 B08256.13;01721 B08256.10;02699 B08256.14;03141 B08256.12;02699 B08256.110;03141 B08256.4;03235 B08256.7;03623 B08256.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1322873) 33554432, degreeTerms% "00502 1;00503 -1;01336 -1;02580 -1;02699 -1;03141 -1;01730 -1;03153 -1;03235 -1;03623 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00503 B08256.111;01336 B08256.112;02580 B08256.11;02699 B08256.14;03141 B08256.12;01730 B08256.5;03153 B08256.6;03235 B08256.7;03623 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1322873) 33554432, degreeTerms% "00502 1;00503 -1;01336 -1;02580 -1;02699 -1;03141 -1;01730 -1;03153 -1;03235 -1;03623 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (222097) 16777216, degreeTerms% "01294 1;01305 -1;04075 -1;04325 -1;07254 -1;07790 -1;05498 -2;06669 -2;09863 -2;10482 -2;08345 -1;09225 -1;11003 -1;11429 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01305 B08256.9;04075 B08256.15;04325 B08256.16;05498 B08256.17;06669 B08256.18;05498 B08256.19;06669 B08256.20;08345 B08256.21;09225 B08256.22;07254 B08256.23;07790 B08256.24;09863 B08256.25;10482 B08256.26;09863 B08256.27;10482 B08256.28;11003 B08256.29;11429 B08256.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (797477) 67108864, degreeTerms% "01294 1;01301 -1;04217 -1;04325 -1;07603 -1;07790 -1;06215 -2;06669 -2;10282 -2;10482 -2;09095 -1;09225 -1;11204 -1;11429 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01301 B08256.9;04217 B08256.31;04325 B08256.16;06215 B08256.32;06669 B08256.18;06215 B08256.33;06669 B08256.20;09095 B08256.34;09225 B08256.22;07603 B08256.35;07790 B08256.24;10282 B08256.36;10482 B08256.26;10282 B08256.37;10482 B08256.28;11204 B08256.38;11429 B08256.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-926729) 33554432, degreeTerms% "01294 1;01295 -1;07047 -1;07254 -1;07603 -1;07790 -1;09748 -2;09863 -2;10282 -2;10482 -2;10934 -1;11003 -1;11204 -1;11429 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01295 B08256.9;07047 B08256.39;07254 B08256.23;07603 B08256.35;07790 B08256.24;09748 B08256.40;09863 B08256.25;10282 B08256.36;10482 B08256.26;09748 B08256.41;09863 B08256.27;10282 B08256.37;10482 B08256.28;10934 B08256.42;11003 B08256.29;11204 B08256.38;11429 B08256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (186617) 16777216, degreeTerms% "01294 1;01297 -1;04995 -1;05498 -1;06215 -1;06669 -1;09748 -1;09863 -1;10282 -1;10482 -1;07422 -1;08345 -1;09095 -1;09225 -1;10934 -1;11003 -1;11204 -1;11429 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01297 B08256.113;04995 B08256.43;05498 B08256.17;06215 B08256.32;06669 B08256.18;07422 B08256.44;08345 B08256.21;09095 B08256.34;09225 B08256.22;09748 B08256.40;09863 B08256.25;10282 B08256.36;10482 B08256.26;10934 B08256.42;11003 B08256.29;11204 B08256.38;11429 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (186617) 16777216, degreeTerms% "01294 1;01297 -1;04995 -1;05498 -1;06215 -1;06669 -1;09748 -1;09863 -1;10282 -1;10482 -1;07422 -1;08345 -1;09095 -1;09225 -1;10934 -1;11003 -1;11204 -1;11429 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-27579) 16777216, degreeTerms% "07044 1;07049 -1;16779 -1;17457 -1;18954 -1;20047 -1;19896 -1;20219 -1;23534 -1;23705 -1;24482 -2;25064 -2;26007 -2;28155 -2;27612 -2;28666 -2;32230 -2;32730 -2;28077 -1;34730 -1;30316 -1;34897 -1;34917 -1;34995 -1;35037 -1;35130 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07049 B08256.46;16779 B08256.47;17457 B08256.48;18954 B08256.49;20047 B08256.50;19896 B08256.51;20219 B08256.52;23534 B08256.53;23705 B08256.54;24482 B08256.55;25064 B08256.56;26007 B08256.57;28155 B08256.58;27612 B08256.59;28666 B08256.60;32230 B08256.61;32730 B08256.62;24482 B08256.63;25064 B08256.64;26007 B08256.65;28155 B08256.66;27612 B08256.67;28666 B08256.68;32230 B08256.69;32730 B08256.70;28077 B08256.71;34730 B08256.72;30316 B08256.73;34897 B08256.74;34917 B08256.75;34995 B08256.76;35037 B08256.77;35130 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6618981) 33554432, degreeTerms% "07044 1;07048 -1;17029 -1;17457 -1;18985 -1;20047 -1;20110 -1;20219 -1;23656 -1;23705 -1;24702 -2;25064 -2;26102 -2;28155 -2;28435 -2;28666 -2;32598 -2;32730 -2;30414 -1;34730 -1;30516 -1;34897 -1;34953 -1;34995 -1;35079 -1;35130 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07048 B08256.46;17029 B08256.79;17457 B08256.48;18985 B08256.80;20047 B08256.50;20110 B08256.81;20219 B08256.52;23656 B08256.82;23705 B08256.54;24702 B08256.83;25064 B08256.56;26102 B08256.84;28155 B08256.58;28435 B08256.85;28666 B08256.60;32598 B08256.86;32730 B08256.62;24702 B08256.87;25064 B08256.64;26102 B08256.88;28155 B08256.66;28435 B08256.89;28666 B08256.68;32598 B08256.90;32730 B08256.70;30414 B08256.91;34730 B08256.72;30516 B08256.92;34897 B08256.74;34953 B08256.93;34995 B08256.76;35079 B08256.94;35130 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1813245) 33554432, degreeTerms% "07044 1;07047 -1;17662 -1;18954 -1;18985 -1;20047 -1;23488 -1;23534 -1;23656 -1;23705 -1;19041 -2;26007 -2;26102 -2;28155 -2;32138 -2;32230 -2;32598 -2;32730 -2;20818 -1;30316 -1;30516 -1;34897 -1;33097 -1;35037 -1;35079 -1;35130 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07047 B08256.46;17662 B08256.95;18954 B08256.49;18985 B08256.80;20047 B08256.50;23488 B08256.96;23534 B08256.53;23656 B08256.82;23705 B08256.54;19041 B08256.97;26007 B08256.57;26102 B08256.84;28155 B08256.58;32138 B08256.98;32230 B08256.61;32598 B08256.86;32730 B08256.62;19041 B08256.99;26007 B08256.65;26102 B08256.88;28155 B08256.66;32138 B08256.100;32230 B08256.69;32598 B08256.90;32730 B08256.70;20818 B08256.101;30316 B08256.73;30516 B08256.92;34897 B08256.74;33097 B08256.102;35037 B08256.77;35079 B08256.94;35130 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3227239) 67108864, degreeTerms% "07044 1;07046 -1;18930 -1;19896 -1;20110 -1;20219 -1;23488 -1;23534 -1;23656 -1;23705 -1;27445 -2;27612 -2;28435 -2;28666 -2;32138 -2;32230 -2;32598 -2;32730 -2;29663 -1;34917 -1;34953 -1;34995 -1;33097 -1;35037 -1;35079 -1;35130 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07046 B08256.46;18930 B08256.103;19896 B08256.51;20110 B08256.81;20219 B08256.52;23488 B08256.96;23534 B08256.53;23656 B08256.82;23705 B08256.54;27445 B08256.104;27612 B08256.59;28435 B08256.85;28666 B08256.60;32138 B08256.98;32230 B08256.61;32598 B08256.86;32730 B08256.62;27445 B08256.105;27612 B08256.67;28435 B08256.89;28666 B08256.68;32138 B08256.100;32230 B08256.69;32598 B08256.90;32730 B08256.70;29663 B08256.106;34917 B08256.75;34953 B08256.93;34995 B08256.76;33097 B08256.102;35037 B08256.77;35079 B08256.94;35130 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (350029) 16777216, degreeTerms% "07044 1;07045 -1;18060 -1;24482 -1;24702 -1;25064 -1;19041 -1;26007 -1;26102 -1;28155 -1;27445 -1;27612 -1;28435 -1;28666 -1;32138 -1;32230 -1;32598 -1;32730 -1;20000 -1;28077 -1;30414 -1;34730 -1;20818 -1;30316 -1;30516 -1;34897 -1;29663 -1;34917 -1;34953 -1;34995 -1;33097 -1;35037 -1;35079 -1;35130 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07045 B08256.114;18060 B08256.107;24482 B08256.55;24702 B08256.83;25064 B08256.56;19041 B08256.97;26007 B08256.57;26102 B08256.84;28155 B08256.58;27445 B08256.104;27612 B08256.59;28435 B08256.85;28666 B08256.60;32138 B08256.98;32230 B08256.61;32598 B08256.86;32730 B08256.62;20000 B08256.108;28077 B08256.71;30414 B08256.91;34730 B08256.72;20818 B08256.101;30316 B08256.73;30516 B08256.92;34897 B08256.74;29663 B08256.106;34917 B08256.75;34953 B08256.93;34995 B08256.76;33097 B08256.102;35037 B08256.77;35079 B08256.94;35130 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (350029) 16777216, degreeTerms% "07044 1;07045 -1;18060 -1;24482 -1;24702 -1;25064 -1;19041 -1;26007 -1;26102 -1;28155 -1;27445 -1;27612 -1;28435 -1;28666 -1;32138 -1;32230 -1;32598 -1;32730 -1;20000 -1;28077 -1;30414 -1;34730 -1;20818 -1;30316 -1;30516 -1;34897 -1;29663 -1;34917 -1;34953 -1;34995 -1;33097 -1;35037 -1;35079 -1;35130 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7896423) 67108864, degreeTerms% "00490 1;00491 -1;01345 -1;01733 -1;02575 -1;03157 -1;02711 -1;03241 -1;03132 -1;03617 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00491 B08256.0;01345 B08256.1;02575 B08256.2;02711 B08256.110;03132 B08256.4;01733 B08256.5;03157 B08256.6;03241 B08256.7;03617 B08256.8"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-605651) 16777216, degreeTerms% "00490 1;00493 -1;01340 -1;01733 -1;02568 -1;03157 -1;02702 -1;03241 -1;03127 -1;03617 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00493 B08256.0;01340 B08256.112;02568 B08256.11;02702 B08256.14;03127 B08256.12;01733 B08256.5;03157 B08256.6;03241 B08256.7;03617 B08256.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-815347) 16777216, degreeTerms% "00490 1;00503 -1;01296 -1;02575 -1;02568 -1;03157 -1;01713 -1;03132 -1;03127 -1;03617 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00503 B08256.0;01296 B08256.9;01713 B08256.10;02568 B08256.11;03127 B08256.12;02575 B08256.2;03132 B08256.4;03157 B08256.6;03617 B08256.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4042115) 33554432, degreeTerms% "00490 1;00496 -1;01433 -1;02711 -1;02702 -1;03241 -1;01713 -1;03132 -1;03127 -1;03617 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00496 B08256.0;01433 B08256.13;01713 B08256.10;02702 B08256.14;03127 B08256.12;02711 B08256.110;03132 B08256.4;03241 B08256.7;03617 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2736205) 67108864, degreeTerms% "01331 1;01346 -1;04087 -1;04337 -1;07260 -1;07804 -1;05519 -1;06683 -1;09891 -1;10517 -1;05575 -1;06730 -1;09940 -1;10573 -1;08372 -1;09259 -1;11034 -1;11442 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01346 B08256.9;04087 B08256.15;04337 B08256.16;05519 B08256.17;06683 B08256.18;05575 B08256.19;06730 B08256.20;08372 B08256.21;09259 B08256.22;07260 B08256.23;07804 B08256.24;09891 B08256.25;10517 B08256.26;09940 B08256.27;10573 B08256.28;11034 B08256.29;11442 B08256.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1507081) 67108864, degreeTerms% "01331 1;01341 -1;04230 -1;04337 -1;07610 -1;07804 -1;06229 -1;06683 -1;10295 -1;10517 -1;06285 -1;06730 -1;10348 -1;10573 -1;09112 -1;09259 -1;11217 -1;11442 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01341 B08256.9;04230 B08256.31;04337 B08256.16;06229 B08256.32;06683 B08256.18;06285 B08256.33;06730 B08256.20;09112 B08256.34;09259 B08256.22;07610 B08256.35;07804 B08256.24;10295 B08256.115;10517 B08256.26;10348 B08256.37;10573 B08256.28;11217 B08256.38;11442 B08256.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (519095) 67108864, degreeTerms% "01331 1;01332 -1;07054 -1;07260 -1;07610 -1;07804 -1;09752 -1;09891 -1;10295 -1;10517 -1;09786 -1;09940 -1;10348 -1;10573 -1;10943 -1;11034 -1;11217 -1;11442 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01332 B08256.9;07054 B08256.39;07260 B08256.23;07610 B08256.35;07804 B08256.24;09752 B08256.116;09891 B08256.25;10295 B08256.115;10517 B08256.26;09786 B08256.41;09940 B08256.27;10348 B08256.37;10573 B08256.28;10943 B08256.117;11034 B08256.29;11217 B08256.38;11442 B08256.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-531391) 33554432, degreeTerms% "01331 1;01337 -1;04996 -1;05519 -1;06229 -1;06683 -1;09752 -1;09891 -1;10295 -1;10517 -1;07416 -1;08372 -1;09112 -1;09259 -1;10943 -1;11034 -1;11217 -1;11442 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01337 B08256.9;04996 B08256.118;05519 B08256.17;06229 B08256.32;06683 B08256.18;07416 B08256.44;08372 B08256.21;09112 B08256.34;09259 B08256.22;09752 B08256.116;09891 B08256.25;10295 B08256.115;10517 B08256.26;10943 B08256.117;11034 B08256.29;11217 B08256.38;11442 B08256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7803977) 67108864, degreeTerms% "01331 1;01334 -1;05038 -1;05575 -1;06285 -1;06730 -1;09786 -1;09940 -1;10348 -1;10573 -1;07416 -1;08372 -1;09112 -1;09259 -1;10943 -1;11034 -1;11217 -1;11442 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01334 B08256.9;05038 B08256.45;05575 B08256.19;06285 B08256.33;06730 B08256.20;07416 B08256.44;08372 B08256.21;09112 B08256.34;09259 B08256.22;09786 B08256.41;09940 B08256.27;10348 B08256.37;10573 B08256.28;10943 B08256.117;11034 B08256.29;11217 B08256.38;11442 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (416093) 33554432, degreeTerms% "07050 1;07056 -1;16781 -1;17458 -1;18956 -1;20049 -1;19899 -1;20221 -1;23535 -1;23707 -1;24484 -1;25065 -1;26009 -1;28157 -1;27616 -1;28668 -1;32231 -1;32732 -1;24499 -1;25072 -1;26016 -1;28165 -1;27624 -1;28684 -1;32239 -1;32741 -1;28076 -1;34734 -1;30315 -1;34898 -1;34920 -1;34996 -1;35038 -1;35131 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07056 B08256.46;16781 B08256.47;17458 B08256.48;18956 B08256.49;20049 B08256.50;19899 B08256.51;20221 B08256.52;23535 B08256.53;23707 B08256.54;24484 B08256.55;25065 B08256.56;26009 B08256.57;28157 B08256.58;27616 B08256.59;28668 B08256.60;32231 B08256.61;32732 B08256.62;24499 B08256.63;25072 B08256.64;26016 B08256.65;28165 B08256.66;27624 B08256.67;28684 B08256.68;32239 B08256.69;32741 B08256.70;28076 B08256.71;34734 B08256.72;30315 B08256.73;34898 B08256.74;34920 B08256.75;34996 B08256.76;35038 B08256.77;35131 B08256.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-8338239) 33554432, degreeTerms% "07050 1;07055 -1;17018 -1;17458 -1;18980 -1;20049 -1;20111 -1;20221 -1;23657 -1;23707 -1;24679 -1;25065 -1;26088 -1;28157 -1;28437 -1;28668 -1;32600 -1;32732 -1;24693 -1;25072 -1;26095 -1;28165 -1;28453 -1;28684 -1;32609 -1;32741 -1;30408 -1;34734 -1;30511 -1;34898 -1;34954 -1;34996 -1;35080 -1;35131 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07055 B08256.46;17018 B08256.79;17458 B08256.48;18980 B08256.80;20049 B08256.50;20111 B08256.81;20221 B08256.52;23657 B08256.82;23707 B08256.54;24679 B08256.83;25065 B08256.56;26088 B08256.84;28157 B08256.58;28437 B08256.85;28668 B08256.60;32600 B08256.86;32732 B08256.62;24693 B08256.87;25072 B08256.64;26095 B08256.88;28165 B08256.66;28453 B08256.89;28684 B08256.68;32609 B08256.90;32741 B08256.70;30408 B08256.91;34734 B08256.72;30511 B08256.92;34898 B08256.74;34954 B08256.93;34996 B08256.76;35080 B08256.94;35131 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1098713) 33554432, degreeTerms% "07050 1;07054 -1;17663 -1;18956 -1;18980 -1;20049 -1;23489 -1;23535 -1;23657 -1;23707 -1;19039 -1;26009 -1;26088 -1;28157 -1;32138 -1;32231 -1;32600 -1;32732 -1;19051 -1;26016 -1;26095 -1;28165 -1;32144 -1;32239 -1;32609 -1;32741 -1;20817 -1;30315 -1;30511 -1;34898 -1;33096 -1;35038 -1;35080 -1;35131 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07054 B08256.46;17663 B08256.95;18956 B08256.49;18980 B08256.80;20049 B08256.50;23489 B08256.96;23535 B08256.53;23657 B08256.82;23707 B08256.54;19039 B08256.97;26009 B08256.57;26088 B08256.84;28157 B08256.58;32138 B08256.119;32231 B08256.61;32600 B08256.86;32732 B08256.62;19051 B08256.99;26016 B08256.65;26095 B08256.88;28165 B08256.66;32144 B08256.100;32239 B08256.69;32609 B08256.90;32741 B08256.70;20817 B08256.101;30315 B08256.73;30511 B08256.92;34898 B08256.74;33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2148831) 67108864, degreeTerms% "07050 1;07053 -1;18932 -1;19899 -1;20111 -1;20221 -1;23489 -1;23535 -1;23657 -1;23707 -1;27445 -1;27616 -1;28437 -1;28668 -1;32138 -1;32231 -1;32600 -1;32732 -1;27454 -1;27624 -1;28453 -1;28684 -1;32144 -1;32239 -1;32609 -1;32741 -1;29662 -1;34920 -1;34954 -1;34996 -1;33096 -1;35038 -1;35080 -1;35131 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07053 B08256.46;18932 B08256.103;19899 B08256.51;20111 B08256.81;20221 B08256.52;23489 B08256.96;23535 B08256.53;23657 B08256.82;23707 B08256.54;27445 B08256.120;27616 B08256.59;28437 B08256.85;28668 B08256.60;32138 B08256.119;32231 B08256.61;32600 B08256.86;32732 B08256.62;27454 B08256.105;27624 B08256.67;28453 B08256.89;28684 B08256.68;32144 B08256.100;32239 B08256.69;32609 B08256.90;32741 B08256.70;29662 B08256.106;34920 B08256.75;34954 B08256.93;34996 B08256.76;33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1621351) 67108864, degreeTerms% "07050 1;07052 -1;18056 -1;24484 -1;24679 -1;25065 -1;19039 -1;26009 -1;26088 -1;28157 -1;27445 -1;27616 -1;28437 -1;28668 -1;32138 -1;32231 -1;32600 -1;32732 -1;19999 -1;28076 -1;30408 -1;34734 -1;20817 -1;30315 -1;30511 -1;34898 -1;29662 -1;34920 -1;34954 -1;34996 -1;33096 -1;35038 -1;35080 -1;35131 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07052 B08256.46;18056 B08256.107;24484 B08256.55;24679 B08256.83;25065 B08256.56;19039 B08256.97;26009 B08256.57;26088 B08256.84;28157 B08256.58;27445 B08256.120;27616 B08256.59;28437 B08256.85;28668 B08256.60;32138 B08256.119;32231 B08256.61;32600 B08256.86;32732 B08256.62;19999 B08256.108;28076 B08256.71;30408 B08256.91;34734 B08256.72;20817 B08256.101;30315 B08256.73;30511 B08256.92;34898 B08256.74;29662 B08256.106;34920 B08256.75;34954 B08256.93;34996 B08256.76;33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3475219) 67108864, degreeTerms% "07050 1;07051 -1;18081 -1;24499 -1;24693 -1;25072 -1;19051 -1;26016 -1;26095 -1;28165 -1;27454 -1;27624 -1;28453 -1;28684 -1;32144 -1;32239 -1;32609 -1;32741 -1;19999 -1;28076 -1;30408 -1;34734 -1;20817 -1;30315 -1;30511 -1;34898 -1;29662 -1;34920 -1;34954 -1;34996 -1;33096 -1;35038 -1;35080 -1;35131 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07051 B08256.46;18081 B08256.109;24499 B08256.63;24693 B08256.87;25072 B08256.64;19051 B08256.99;26016 B08256.65;26095 B08256.88;28165 B08256.66;27454 B08256.105;27624 B08256.67;28453 B08256.89;28684 B08256.68;32144 B08256.100;32239 B08256.69;32609 B08256.90;32741 B08256.70;19999 B08256.108;28076 B08256.71;30408 B08256.91;34734 B08256.72;20817 B08256.101;30315 B08256.73;30511 B08256.92;34898 B08256.74;29662 B08256.106;34920 B08256.75;34954 B08256.93;34996 B08256.76;33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-27478303) 67108864, degreeTerms% "00514 1;00515 -1;01366 -1;01745 -1;02614 -1;03191 -1;02669 -1;03186 -1;03182 -1;03633 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00515 B08256.0;01366 B08256.121;02669 B08256.2;02614 B08256.3;03182 B08256.122;01745 B08256.5;03186 B08256.6;03191 B08256.123;03633 B08256.8"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2279469) 33554432, degreeTerms% "00514 1;00517 -1;01361 -1;01745 -1;02665 -1;03191 -1;02610 -1;03186 -1;03177 -1;03633 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00517 B08256.0;01361 B08256.112;02610 B08256.11;02665 B08256.124;03177 B08256.12;01745 B08256.5;03186 B08256.6;03191 B08256.123;03633 B08256.8"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-19209719) 67108864, degreeTerms% "00514 1;00519 -1;01357 -1;02614 -1;02665 -1;03191 -1;01741 -1;03182 -1;03177 -1;03633 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00519 B08256.0;01357 B08256.125;01741 B08256.10;02665 B08256.124;03177 B08256.12;02614 B08256.3;03182 B08256.122;03191 B08256.123;03633 B08256.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5934067) 67108864, degreeTerms% "00514 1;00521 -1;01354 -1;02669 -1;02610 -1;03186 -1;01741 -1;03182 -1;03177 -1;03633 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00521 B08256.126;01354 B08256.9;01741 B08256.10;02610 B08256.11;03177 B08256.12;02669 B08256.2;03182 B08256.122;03186 B08256.6;03633 B08256.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-764087) 16777216, degreeTerms% "01352 1;01367 -1;04093 -1;04343 -1;07266 -1;07811 -1;05533 -1;06697 -1;09898 -1;10524 -1;05561 -1;06723 -1;09933 -1;10566 -1;08386 -1;09266 -1;11041 -1;11449 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01367 B08256.9;04093 B08256.15;04343 B08256.16;05533 B08256.17;06697 B08256.18;05561 B08256.19;06723 B08256.20;08386 B08256.21;09266 B08256.22;07266 B08256.23;07811 B08256.24;09898 B08256.25;10524 B08256.26;09933 B08256.27;10566 B08256.28;11041 B08256.29;11449 B08256.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7641833) 67108864, degreeTerms% "01352 1;01362 -1;04235 -1;04343 -1;07614 -1;07811 -1;06243 -1;06697 -1;10302 -1;10524 -1;06271 -1;06723 -1;10341 -1;10566 -1;09119 -1;09266 -1;11224 -1;11449 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01362 B08256.9;04235 B08256.31;04343 B08256.16;06243 B08256.32;06697 B08256.18;06271 B08256.33;06723 B08256.20;09119 B08256.34;09266 B08256.22;07614 B08256.35;07811 B08256.24;10302 B08256.115;10524 B08256.26;10341 B08256.37;10566 B08256.28;11224 B08256.38;11449 B08256.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1285213) 16777216, degreeTerms% "01352 1;01353 -1;07061 -1;07266 -1;07614 -1;07811 -1;09756 -1;09898 -1;10302 -1;10524 -1;09782 -1;09933 -1;10341 -1;10566 -1;10953 -1;11041 -1;11224 -1;11449 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01353 B08256.9;07061 B08256.39;07266 B08256.23;07614 B08256.35;07811 B08256.24;09756 B08256.127;09898 B08256.25;10302 B08256.115;10524 B08256.26;09782 B08256.41;09933 B08256.27;10341 B08256.37;10566 B08256.28;10953 B08256.117;11041 B08256.29;11224 B08256.38;11449 B08256.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6932947) 67108864, degreeTerms% "01352 1;01358 -1;05009 -1;05533 -1;06243 -1;06697 -1;09756 -1;09898 -1;10302 -1;10524 -1;07428 -1;08386 -1;09119 -1;09266 -1;10953 -1;11041 -1;11224 -1;11449 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01358 B08256.9;05009 B08256.43;05533 B08256.17;06243 B08256.32;06697 B08256.18;07428 B08256.44;08386 B08256.21;09119 B08256.34;09266 B08256.22;09756 B08256.127;09898 B08256.25;10302 B08256.115;10524 B08256.26;10953 B08256.117;11041 B08256.29;11224 B08256.38;11449 B08256.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1928251) 67108864, degreeTerms% "01352 1;01355 -1;05027 -1;05561 -1;06271 -1;06723 -1;09782 -1;09933 -1;10341 -1;10566 -1;07428 -1;08386 -1;09119 -1;09266 -1;10953 -1;11041 -1;11224 -1;11449 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01355 B08256.9;05027 B08256.45;05561 B08256.19;06271 B08256.33;06723 B08256.20;07428 B08256.44;08386 B08256.21;09119 B08256.34;09266 B08256.22;09782 B08256.41;09933 B08256.27;10341 B08256.37;10566 B08256.28;10953 B08256.117;11041 B08256.29;11224 B08256.38;11449 B08256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (23203) 33554432, degreeTerms% "07057 1;07063 -1;16782 -1;17459 -1;18957 -1;20050 -1;19900 -1;20222 -1;23536 -1;23708 -1;24486 -1;25067 -1;26011 -1;28158 -1;27617 -1;28669 -1;32232 -1;32733 -1;24497 -1;25071 -1;26014 -1;28164 -1;27623 -1;28683 -1;32238 -1;32740 -1;28079 -1;34735 -1;30318 -1;34899 -1;34921 -1;34997 -1;35039 -1;35132 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07063 B08256.46;16782 B08256.47;17459 B08256.48;18957 B08256.49;20050 B08256.50;19900 B08256.51;20222 B08256.52;23536 B08256.53;23708 B08256.54;24486 B08256.55;25067 B08256.56;26011 B08256.57;28158 B08256.58;27617 B08256.59;28669 B08256.60;32232 B08256.61;32733 B08256.62;24497 B08256.63;25071 B08256.64;26014 B08256.65;28164 B08256.66;27623 B08256.67;28683 B08256.68;32238 B08256.69;32740 B08256.70;28079 B08256.71;34735 B08256.72;30318 B08256.73;34899 B08256.74;34921 B08256.75;34997 B08256.76;35039 B08256.77;35132 B08256.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-341665) 1048576, degreeTerms% "07057 1;07062 -1;17019 -1;17459 -1;18981 -1;20050 -1;20112 -1;20222 -1;23658 -1;23708 -1;24692 -1;25067 -1;26093 -1;28158 -1;28438 -1;28669 -1;32601 -1;32733 -1;24680 -1;25071 -1;26090 -1;28164 -1;28452 -1;28683 -1;32608 -1;32740 -1;30411 -1;34735 -1;30513 -1;34899 -1;34955 -1;34997 -1;35081 -1;35132 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07062 B08256.46;17019 B08256.128;17459 B08256.48;18981 B08256.129;20050 B08256.50;20112 B08256.81;20222 B08256.52;23658 B08256.82;23708 B08256.54;24692 B08256.83;25067 B08256.56;26093 B08256.84;28158 B08256.58;28438 B08256.85;28669 B08256.60;32601 B08256.86;32733 B08256.62;24680 B08256.87;25071 B08256.64;26090 B08256.88;28164 B08256.66;28452 B08256.89;28683 B08256.68;32608 B08256.90;32740 B08256.70;30411 B08256.130;34735 B08256.72;30513 B08256.131;34899 B08256.74;34955 B08256.93;34997 B08256.76;35081 B08256.94;35132 B08256.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (584971) 16777216, degreeTerms% "07057 1;07061 -1;17664 -1;18957 -1;18981 -1;20050 -1;23490 -1;23536 -1;23658 -1;23708 -1;19042 -1;26011 -1;26093 -1;28158 -1;32139 -1;32232 -1;32601 -1;32733 -1;19045 -1;26014 -1;26090 -1;28164 -1;32143 -1;32238 -1;32608 -1;32740 -1;20820 -1;30318 -1;30513 -1;34899 -1;33098 -1;35039 -1;35081 -1;35132 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07061 B08256.46;17664 B08256.95;18957 B08256.49;18981 B08256.129;20050 B08256.50;23490 B08256.96;23536 B08256.53;23658 B08256.82;23708 B08256.54;19042 B08256.97;26011 B08256.57;26093 B08256.84;28158 B08256.58;32139 B08256.98;32232 B08256.61;32601 B08256.86;32733 B08256.62;19045 B08256.99;26014 B08256.65;26090 B08256.88;28164 B08256.66;32143 B08256.100;32238 B08256.69;32608 B08256.90;32740 B08256.70;20820 B08256.101;30318 B08256.73;30513 B08256.131;34899 B08256.74;33098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4643205) 67108864, degreeTerms% "07057 1;07060 -1;18933 -1;19900 -1;20112 -1;20222 -1;23490 -1;23536 -1;23658 -1;23708 -1;27448 -1;27617 -1;28438 -1;28669 -1;32139 -1;32232 -1;32601 -1;32733 -1;27453 -1;27623 -1;28452 -1;28683 -1;32143 -1;32238 -1;32608 -1;32740 -1;29665 -1;34921 -1;34955 -1;34997 -1;33098 -1;35039 -1;35081 -1;35132 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07060 B08256.46;18933 B08256.103;19900 B08256.51;20112 B08256.81;20222 B08256.52;23490 B08256.96;23536 B08256.53;23658 B08256.82;23708 B08256.54;27448 B08256.104;27617 B08256.59;28438 B08256.85;28669 B08256.60;32139 B08256.98;32232 B08256.61;32601 B08256.86;32733 B08256.62;27453 B08256.105;27623 B08256.67;28452 B08256.89;28683 B08256.68;32143 B08256.100;32238 B08256.69;32608 B08256.90;32740 B08256.70;29665 B08256.106;34921 B08256.75;34955 B08256.93;34997 B08256.76;33098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (9125747) 67108864, degreeTerms% "07057 1;07059 -1;18061 -1;24486 -1;24692 -1;25067 -1;19042 -1;26011 -1;26093 -1;28158 -1;27448 -1;27617 -1;28438 -1;28669 -1;32139 -1;32232 -1;32601 -1;32733 -1;20001 -1;28079 -1;30411 -1;34735 -1;20820 -1;30318 -1;30513 -1;34899 -1;29665 -1;34921 -1;34955 -1;34997 -1;33098 -1;35039 -1;35081 -1;35132 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07059 B08256.46;18061 B08256.107;24486 B08256.55;24692 B08256.83;25067 B08256.56;19042 B08256.97;26011 B08256.57;26093 B08256.84;28158 B08256.58;27448 B08256.104;27617 B08256.59;28438 B08256.85;28669 B08256.60;32139 B08256.98;32232 B08256.61;32601 B08256.86;32733 B08256.62;20001 B08256.108;28079 B08256.71;30411 B08256.130;34735 B08256.72;20820 B08256.101;30318 B08256.73;30513 B08256.131;34899 B08256.74;29665 B08256.106;34921 B08256.75;34955 B08256.93;34997 B08256.76;33098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-42275) 4194304, degreeTerms% "07057 1;07058 -1;18066 -1;24497 -1;24680 -1;25071 -1;19045 -1;26014 -1;26090 -1;28164 -1;27453 -1;27623 -1;28452 -1;28683 -1;32143 -1;32238 -1;32608 -1;32740 -1;20001 -1;28079 -1;30411 -1;34735 -1;20820 -1;30318 -1;30513 -1;34899 -1;29665 -1;34921 -1;34955 -1;34997 -1;33098 -1;35039 -1;35081 -1;35132 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07058 B08256.46;18066 B08256.109;24497 B08256.63;24680 B08256.87;25071 B08256.64;19045 B08256.99;26014 B08256.65;26090 B08256.88;28164 B08256.66;27453 B08256.105;27623 B08256.67;28452 B08256.89;28683 B08256.68;32143 B08256.100;32238 B08256.69;32608 B08256.90;32740 B08256.70;20001 B08256.108;28079 B08256.71;30411 B08256.130;34735 B08256.72;20820 B08256.101;30318 B08256.73;30513 B08256.131;34899 B08256.74;29665 B08256.106;34921 B08256.75;34955 B08256.93;34997 B08256.76;33098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2621249) 67108864, degreeTerms% "07064 1;07070 -1;16783 -1;17460 -1;18950 -1;20052 -1;19898 -1;20224 -1;23538 -1;23711 -1;24487 -1;25068 -1;26000 -1;28160 -1;27615 -1;28671 -1;32236 -1;32737 -1;24500 -1;25073 -1;26001 -1;28167 -1;27622 -1;28686 -1;32243 -1;32745 -1;28081 -1;34736 -1;30310 -1;34900 -1;34922 -1;34998 -1;35040 -1;35133 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07070 B08256.46;16783 B08256.47;17460 B08256.48;18950 B08256.49;20052 B08256.50;19898 B08256.51;20224 B08256.52;23538 B08256.53;23711 B08256.54;24487 B08256.55;25068 B08256.56;26000 B08256.57;28160 B08256.58;27615 B08256.59;28671 B08256.60;32236 B08256.61;32737 B08256.62;24500 B08256.63;25073 B08256.64;26001 B08256.65;28167 B08256.66;27622 B08256.67;28686 B08256.68;32243 B08256.69;32745 B08256.70;28081 B08256.71;34736 B08256.72;30310 B08256.73;34900 B08256.74;34922 B08256.75;34998 B08256.76;35040 B08256.77;35133 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1643307) 8388608, degreeTerms% "07064 1;07069 -1;17030 -1;17460 -1;18976 -1;20052 -1;20114 -1;20224 -1;23661 -1;23711 -1;24703 -1;25068 -1;26082 -1;28160 -1;28440 -1;28671 -1;32605 -1;32737 -1;24706 -1;25073 -1;26084 -1;28167 -1;28455 -1;28686 -1;32613 -1;32745 -1;30404 -1;34736 -1;30501 -1;34900 -1;34956 -1;34998 -1;35082 -1;35133 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07069 B08256.46;17030 B08256.79;17460 B08256.48;18976 B08256.80;20052 B08256.50;20114 B08256.81;20224 B08256.52;23661 B08256.82;23711 B08256.54;24703 B08256.83;25068 B08256.56;26082 B08256.84;28160 B08256.58;28440 B08256.85;28671 B08256.60;32605 B08256.86;32737 B08256.62;24706 B08256.87;25073 B08256.64;26084 B08256.88;28167 B08256.66;28455 B08256.89;28686 B08256.68;32613 B08256.90;32745 B08256.70;30404 B08256.91;34736 B08256.72;30501 B08256.92;34900 B08256.74;34956 B08256.93;34998 B08256.76;35082 B08256.94;35133 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1588199) 67108864, degreeTerms% "07064 1;07068 -1;17659 -1;18950 -1;18976 -1;20052 -1;23491 -1;23538 -1;23661 -1;23711 -1;19033 -1;26000 -1;26082 -1;28160 -1;32141 -1;32236 -1;32605 -1;32737 -1;19036 -1;26001 -1;26084 -1;28167 -1;32147 -1;32243 -1;32613 -1;32745 -1;20813 -1;30310 -1;30501 -1;34900 -1;33100 -1;35040 -1;35082 -1;35133 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07068 B08256.46;17659 B08256.95;18950 B08256.49;18976 B08256.80;20052 B08256.50;23491 B08256.96;23538 B08256.53;23661 B08256.82;23711 B08256.54;19033 B08256.97;26000 B08256.57;26082 B08256.84;28160 B08256.58;32141 B08256.119;32236 B08256.61;32605 B08256.86;32737 B08256.62;19036 B08256.99;26001 B08256.65;26084 B08256.88;28167 B08256.66;32147 B08256.100;32243 B08256.69;32613 B08256.90;32745 B08256.70;20813 B08256.101;30310 B08256.73;30501 B08256.92;34900 B08256.74;33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (6418607) 67108864, degreeTerms% "07064 1;07067 -1;18922 -1;19898 -1;20114 -1;20224 -1;23491 -1;23538 -1;23661 -1;23711 -1;27447 -1;27615 -1;28440 -1;28671 -1;32141 -1;32236 -1;32605 -1;32737 -1;27452 -1;27622 -1;28455 -1;28686 -1;32147 -1;32243 -1;32613 -1;32745 -1;29666 -1;34922 -1;34956 -1;34998 -1;33100 -1;35040 -1;35082 -1;35133 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07067 B08256.46;18922 B08256.103;19898 B08256.51;20114 B08256.81;20224 B08256.52;23491 B08256.96;23538 B08256.53;23661 B08256.82;23711 B08256.54;27447 B08256.120;27615 B08256.59;28440 B08256.85;28671 B08256.60;32141 B08256.119;32236 B08256.61;32605 B08256.86;32737 B08256.62;27452 B08256.105;27622 B08256.67;28455 B08256.89;28686 B08256.68;32147 B08256.100;32243 B08256.69;32613 B08256.90;32745 B08256.70;29666 B08256.106;34922 B08256.75;34956 B08256.93;34998 B08256.76;33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (715755) 67108864, degreeTerms% "07064 1;07066 -1;18059 -1;24487 -1;24703 -1;25068 -1;19033 -1;26000 -1;26082 -1;28160 -1;27447 -1;27615 -1;28440 -1;28671 -1;32141 -1;32236 -1;32605 -1;32737 -1;20003 -1;28081 -1;30404 -1;34736 -1;20813 -1;30310 -1;30501 -1;34900 -1;29666 -1;34922 -1;34956 -1;34998 -1;33100 -1;35040 -1;35082 -1;35133 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07066 B08256.46;18059 B08256.107;24487 B08256.55;24703 B08256.83;25068 B08256.56;19033 B08256.97;26000 B08256.57;26082 B08256.84;28160 B08256.58;27447 B08256.120;27615 B08256.59;28440 B08256.85;28671 B08256.60;32141 B08256.119;32236 B08256.61;32605 B08256.86;32737 B08256.62;20003 B08256.108;28081 B08256.71;30404 B08256.91;34736 B08256.72;20813 B08256.101;30310 B08256.73;30501 B08256.92;34900 B08256.74;29666 B08256.106;34922 B08256.75;34956 B08256.93;34998 B08256.76;33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08304
end
