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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08064
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P021
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-216689) 16777216, degreeTerms% "06993 1;06995 -1;22017 -1;22472 -1;24396 -1;24448 -1;26276 -2;26419 -2;27181 -2;27281 -2;30699 -1;30744 -1;31235 -1;31288 -1;32463 -1;32521 -1;33013 -1;33082 -1;33737 -2;33828 -2;34283 -2;34388 -2;34518 -1;34590 -1;34632 -1;34682 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06995 B08064.0;22017 B08064.95;22472 B08064.72;24396 B08064.86;24448 B08064.73;26276 B08064.93;26419 B08064.115;27181 B08064.87;27281 B08064.75;26276 B08064.96;26419 B08064.116;27181 B08064.88;27281 B08064.77;30699 B08064.94;30744 B08064.78;31235 B08064.89;31288 B08064.79;32463 B08064.17;32521 B08064.18;33013 B08064.19;33082 B08064.20;33737 B08064.21;33828 B08064.22;34283 B08064.23;34388 B08064.24;33737 B08064.25;33828 B08064.26;34283 B08064.27;34388 B08064.28;34518 B08064.29;34590 B08064.30;34632 B08064.31;34682 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-197029) 67108864, degreeTerms% "06993 1;06994 -1;25119 -1;25304 -1;25473 -1;25580 -1;28765 -2;28909 -2;29481 -2;29650 -2;31581 -1;31623 -1;31979 -1;32028 -1;32463 -1;32521 -1;33013 -1;33082 -1;33737 -2;33828 -2;34283 -2;34388 -2;34518 -1;34590 -1;34632 -1;34682 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06994 B08064.0;25119 B08064.1;25304 B08064.2;25473 B08064.109;25580 B08064.4;28765 B08064.5;28909 B08064.6;29481 B08064.7;29650 B08064.8;28765 B08064.9;28909 B08064.10;29481 B08064.11;29650 B08064.12;31581 B08064.13;31623 B08064.14;31979 B08064.15;32028 B08064.16;32463 B08064.17;32521 B08064.18;33013 B08064.19;33082 B08064.20;33737 B08064.21;33828 B08064.22;34283 B08064.23;34388 B08064.24;33737 B08064.25;33828 B08064.26;34283 B08064.27;34388 B08064.28;34518 B08064.29;34590 B08064.30;34632 B08064.31;34682 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-426939) 16777216, degreeTerms% "03499 1;03502 -1;07004 -1;08221 -1;10916 -2;11748 -2;14293 -1;14479 -1;13343 -1;14591 -1;15094 -2;15393 -2;15693 -1;15792 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03502 B08064.33;07004 B08064.49;08221 B08064.34;10916 B08064.97;11748 B08064.36;10916 B08064.98;11748 B08064.38;14293 B08064.52;14479 B08064.40;13343 B08064.53;14591 B08064.42;15094 B08064.54;15393 B08064.44;15094 B08064.55;15393 B08064.46;15693 B08064.56;15792 B08064.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-884907) 67108864, degreeTerms% "03499 1;03506 -1;06939 -1;08221 -1;10848 -2;11748 -2;14232 -1;14479 -1;13186 -1;14591 -1;14992 -2;15393 -2;15630 -1;15792 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03506 B08064.33;06939 B08064.0;08221 B08064.34;10848 B08064.35;11748 B08064.36;10848 B08064.37;11748 B08064.38;14232 B08064.39;14479 B08064.40;13186 B08064.41;14591 B08064.42;14992 B08064.43;15393 B08064.44;14992 B08064.45;15393 B08064.46;15630 B08064.120;15792 B08064.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-638241) 33554432, degreeTerms% "03499 1;03501 -1;08999 -1;10916 -1;10848 -1;11748 -1;13413 -1;14293 -1;14232 -1;14479 -1;13910 -1;15094 -1;14992 -1;15393 -1;15442 -1;15693 -1;15630 -1;15792 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03501 B08064.57;08999 B08064.58;10848 B08064.35;10916 B08064.97;11748 B08064.36;13413 B08064.111;14232 B08064.39;14293 B08064.52;14479 B08064.40;13910 B08064.60;14992 B08064.43;15094 B08064.54;15393 B08064.44;15442 B08064.112;15630 B08064.120;15693 B08064.56;15792 B08064.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-638241) 33554432, degreeTerms% "03499 1;03501 -1;08999 -1;10916 -1;10848 -1;11748 -1;13413 -1;14293 -1;14232 -1;14479 -1;13910 -1;15094 -1;14992 -1;15393 -1;15442 -1;15693 -1;15630 -1;15792 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-999353) 67108864, degreeTerms% "03499 1;03500 -1;12059 -1;13343 -1;13186 -1;14591 -1;13910 -2;15094 -2;14992 -2;15393 -2;15442 -1;15693 -1;15630 -1;15792 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03500 B08064.33;12059 B08064.62;13186 B08064.41;13343 B08064.53;14591 B08064.42;13910 B08064.60;14992 B08064.43;15094 B08064.54;15393 B08064.44;13910 B08064.63;14992 B08064.45;15094 B08064.55;15393 B08064.46;15442 B08064.112;15630 B08064.120;15693 B08064.56;15792 B08064.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-573491) 67108864, degreeTerms% "06999 1;07004 -1;16671 -1;17450 -1;18826 -2;19892 -2;23163 -1;23479 -1;22475 -1;24452 -1;26422 -2;27284 -2;30746 -1;31290 -1;25306 -1;25582 -1;28912 -2;29653 -2;31625 -1;32030 -1;32522 -1;33083 -1;33829 -2;34389 -2;34591 -1;34683 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07004 B08064.0;16671 B08064.64;17450 B08064.65;18826 B08064.66;19892 B08064.67;18826 B08064.68;19892 B08064.69;23163 B08064.70;23479 B08064.71;22475 B08064.72;24452 B08064.73;26422 B08064.115;27284 B08064.75;26422 B08064.116;27284 B08064.77;30746 B08064.78;31290 B08064.79;25306 B08064.2;25582 B08064.4;28912 B08064.6;29653 B08064.8;28912 B08064.10;29653 B08064.12;31625 B08064.14;32030 B08064.16;32522 B08064.18;33083 B08064.20;33829 B08064.22;34389 B08064.24;33829 B08064.26;34389 B08064.28;34591 B08064.30;34683 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (447649) 67108864, degreeTerms% "06999 1;07003 -1;17272 -1;17450 -1;19721 -2;19892 -2;23415 -1;23479 -1;24400 -1;24452 -1;27184 -2;27284 -2;31238 -1;31290 -1;25476 -1;25582 -1;29484 -2;29653 -2;31982 -1;32030 -1;33014 -1;33083 -1;34284 -2;34389 -2;34633 -1;34683 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07003 B08064.0;17272 B08064.108;17450 B08064.65;19721 B08064.83;19892 B08064.67;19721 B08064.84;19892 B08064.69;23415 B08064.85;23479 B08064.71;24400 B08064.86;24452 B08064.73;27184 B08064.87;27284 B08064.75;27184 B08064.88;27284 B08064.77;31238 B08064.89;31290 B08064.79;25476 B08064.109;25582 B08064.4;29484 B08064.7;29653 B08064.8;29484 B08064.11;29653 B08064.12;31982 B08064.15;32030 B08064.16;33014 B08064.19;33083 B08064.20;34284 B08064.23;34389 B08064.24;34284 B08064.27;34389 B08064.28;34633 B08064.31;34683 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (71815) 67108864, degreeTerms% "06999 1;07002 -1;18605 -1;18826 -1;19721 -1;19892 -1;22879 -1;23163 -1;23415 -1;23479 -1;26273 -1;26422 -1;27184 -1;27284 -1;30702 -1;30746 -1;31238 -1;31290 -1;28768 -1;28912 -1;29484 -1;29653 -1;31584 -1;31625 -1;31982 -1;32030 -1;33738 -1;33829 -1;34284 -1;34389 -1;34519 -1;34591 -1;34633 -1;34683 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07002 B08064.90;18605 B08064.91;18826 B08064.66;19721 B08064.83;19892 B08064.67;22879 B08064.92;23163 B08064.70;23415 B08064.85;23479 B08064.71;26273 B08064.93;26422 B08064.115;27184 B08064.87;27284 B08064.75;30702 B08064.94;30746 B08064.78;31238 B08064.89;31290 B08064.79;28768 B08064.5;28912 B08064.6;29484 B08064.7;29653 B08064.8;31584 B08064.13;31625 B08064.14;31982 B08064.15;32030 B08064.16;33738 B08064.21;33829 B08064.22;34284 B08064.23;34389 B08064.24;34519 B08064.29;34591 B08064.30;34633 B08064.31;34683 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (71815) 67108864, degreeTerms% "06999 1;07002 -1;18605 -1;18826 -1;19721 -1;19892 -1;22879 -1;23163 -1;23415 -1;23479 -1;26273 -1;26422 -1;27184 -1;27284 -1;30702 -1;30746 -1;31238 -1;31290 -1;28768 -1;28912 -1;29484 -1;29653 -1;31584 -1;31625 -1;31982 -1;32030 -1;33738 -1;33829 -1;34284 -1;34389 -1;34519 -1;34591 -1;34633 -1;34683 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (89745) 33554432, degreeTerms% "06999 1;07001 -1;22020 -1;22475 -1;24400 -1;24452 -1;26273 -2;26422 -2;27184 -2;27284 -2;30702 -1;30746 -1;31238 -1;31290 -1;32464 -1;32522 -1;33014 -1;33083 -1;33738 -2;33829 -2;34284 -2;34389 -2;34519 -1;34591 -1;34633 -1;34683 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07001 B08064.0;22020 B08064.95;22475 B08064.72;24400 B08064.86;24452 B08064.73;26273 B08064.93;26422 B08064.115;27184 B08064.87;27284 B08064.75;26273 B08064.96;26422 B08064.116;27184 B08064.88;27284 B08064.77;30702 B08064.94;30746 B08064.78;31238 B08064.89;31290 B08064.79;32464 B08064.17;32522 B08064.18;33014 B08064.19;33083 B08064.20;33738 B08064.21;33829 B08064.22;34284 B08064.23;34389 B08064.24;33738 B08064.25;33829 B08064.26;34284 B08064.27;34389 B08064.28;34519 B08064.29;34591 B08064.30;34633 B08064.31;34683 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-393763) 33554432, degreeTerms% "06999 1;07000 -1;25121 -1;25306 -1;25476 -1;25582 -1;28768 -2;28912 -2;29484 -2;29653 -2;31584 -1;31625 -1;31982 -1;32030 -1;32464 -1;32522 -1;33014 -1;33083 -1;33738 -2;33829 -2;34284 -2;34389 -2;34519 -1;34591 -1;34633 -1;34683 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07000 B08064.0;25121 B08064.1;25306 B08064.2;25476 B08064.109;25582 B08064.4;28768 B08064.5;28912 B08064.6;29484 B08064.7;29653 B08064.8;28768 B08064.9;28912 B08064.10;29484 B08064.11;29653 B08064.12;31584 B08064.13;31625 B08064.14;31982 B08064.15;32030 B08064.16;32464 B08064.17;32522 B08064.18;33014 B08064.19;33083 B08064.20;33738 B08064.21;33829 B08064.22;34284 B08064.23;34389 B08064.24;33738 B08064.25;33829 B08064.26;34284 B08064.27;34389 B08064.28;34519 B08064.29;34591 B08064.30;34633 B08064.31;34683 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-434351) 67108864, degreeTerms% "03515 1;03518 -1;07010 -1;08226 -1;10897 -2;11755 -2;14306 -1;14485 -1;13388 -1;14596 -1;15108 -2;15417 -2;15698 -1;15797 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03518 B08064.33;07010 B08064.49;08226 B08064.34;10897 B08064.97;11755 B08064.36;10897 B08064.98;11755 B08064.38;14306 B08064.52;14485 B08064.40;13388 B08064.53;14596 B08064.99;15108 B08064.100;15417 B08064.44;15108 B08064.101;15417 B08064.46;15698 B08064.56;15797 B08064.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-305527) 16777216, degreeTerms% "03515 1;03519 -1;07009 -1;08226 -1;10895 -2;11755 -2;14305 -1;14485 -1;13386 -1;14596 -1;15106 -2;15417 -2;15697 -1;15797 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03519 B08064.33;07009 B08064.0;08226 B08064.34;10895 B08064.35;11755 B08064.36;10895 B08064.37;11755 B08064.38;14305 B08064.39;14485 B08064.40;13386 B08064.41;14596 B08064.99;15106 B08064.43;15417 B08064.44;15106 B08064.45;15417 B08064.46;15697 B08064.120;15797 B08064.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-223881) 67108864, degreeTerms% "03515 1;03517 -1;08974 -1;10897 -1;10895 -1;11755 -1;13392 -1;14306 -1;14305 -1;14485 -1;13898 -1;15108 -1;15106 -1;15417 -1;15424 -1;15698 -1;15697 -1;15797 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03517 B08064.57;08974 B08064.58;10895 B08064.35;10897 B08064.97;11755 B08064.36;13392 B08064.111;14305 B08064.39;14306 B08064.52;14485 B08064.40;13898 B08064.60;15106 B08064.43;15108 B08064.100;15417 B08064.44;15424 B08064.112;15697 B08064.120;15698 B08064.56;15797 B08064.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-223881) 67108864, degreeTerms% "03515 1;03517 -1;08974 -1;10897 -1;10895 -1;11755 -1;13392 -1;14306 -1;14305 -1;14485 -1;13898 -1;15108 -1;15106 -1;15417 -1;15424 -1;15698 -1;15697 -1;15797 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03517 B08064.57;08974 B08064.58;10895 B08064.35;10897 B08064.97;11755 B08064.36;13392 B08064.111;14305 B08064.39;14306 B08064.52;14485 B08064.40;13898 B08064.60;15106 B08064.43;15108 B08064.100;15417 B08064.44;15424 B08064.112;15697 B08064.120;15698 B08064.56;15797 B08064.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-980429) 67108864, degreeTerms% "03515 1;03516 -1;12135 -1;13388 -1;13386 -1;14596 -1;13898 -2;15108 -2;15106 -2;15417 -2;15424 -1;15698 -1;15697 -1;15797 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03516 B08064.33;12135 B08064.62;13386 B08064.41;13388 B08064.53;14596 B08064.99;13898 B08064.60;15106 B08064.43;15108 B08064.100;15417 B08064.44;13898 B08064.63;15106 B08064.45;15108 B08064.101;15417 B08064.46;15424 B08064.112;15697 B08064.120;15698 B08064.56;15797 B08064.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-982201) 67108864, degreeTerms% "07005 1;07010 -1;16672 -1;17451 -1;18823 -2;19893 -2;23165 -1;23480 -1;22482 -1;24453 -1;26424 -2;27288 -2;30747 -1;31291 -1;25309 -1;25585 -1;28918 -2;29659 -2;31626 -1;32031 -1;32523 -1;33084 -1;33830 -2;34390 -2;34592 -1;34684 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07010 B08064.0;16672 B08064.64;17451 B08064.65;18823 B08064.66;19893 B08064.67;18823 B08064.68;19893 B08064.69;23165 B08064.70;23480 B08064.71;22482 B08064.72;24453 B08064.117;26424 B08064.74;27288 B08064.75;26424 B08064.76;27288 B08064.77;30747 B08064.78;31291 B08064.79;25309 B08064.2;25585 B08064.4;28918 B08064.6;29659 B08064.8;28918 B08064.10;29659 B08064.12;31626 B08064.14;32031 B08064.16;32523 B08064.18;33084 B08064.20;33830 B08064.22;34390 B08064.24;33830 B08064.26;34390 B08064.28;34592 B08064.30;34684 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-121) 4096, degreeTerms% "07005 1;07009 -1;17276 -1;17451 -1;19723 -2;19893 -2;23417 -1;23480 -1;24411 -1;24453 -1;27193 -2;27288 -2;31245 -1;31291 -1;25479 -1;25585 -1;29490 -2;29659 -2;31989 -1;32031 -1;33015 -1;33084 -1;34285 -2;34390 -2;34634 -1;34684 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07009 B08064.0;17276 B08064.82;17451 B08064.65;19723 B08064.83;19893 B08064.67;19723 B08064.84;19893 B08064.69;23417 B08064.85;23480 B08064.71;24411 B08064.86;24453 B08064.117;27193 B08064.87;27288 B08064.75;27193 B08064.88;27288 B08064.77;31245 B08064.89;31291 B08064.79;25479 B08064.3;25585 B08064.4;29490 B08064.7;29659 B08064.8;29490 B08064.11;29659 B08064.12;31989 B08064.15;32031 B08064.16;33015 B08064.19;33084 B08064.20;34285 B08064.23;34390 B08064.24;34285 B08064.27;34390 B08064.28;34634 B08064.31;34684 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-352221) 33554432, degreeTerms% "07005 1;07008 -1;18602 -1;18823 -1;19723 -1;19893 -1;22881 -1;23165 -1;23417 -1;23480 -1;26272 -1;26424 -1;27193 -1;27288 -1;30709 -1;30747 -1;31245 -1;31291 -1;28774 -1;28918 -1;29490 -1;29659 -1;31591 -1;31626 -1;31989 -1;32031 -1;33739 -1;33830 -1;34285 -1;34390 -1;34520 -1;34592 -1;34634 -1;34684 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07008 B08064.90;18602 B08064.91;18823 B08064.66;19723 B08064.83;19893 B08064.67;22881 B08064.92;23165 B08064.70;23417 B08064.85;23480 B08064.71;26272 B08064.93;26424 B08064.74;27193 B08064.87;27288 B08064.75;30709 B08064.94;30747 B08064.78;31245 B08064.89;31291 B08064.79;28774 B08064.5;28918 B08064.6;29490 B08064.7;29659 B08064.8;31591 B08064.13;31626 B08064.14;31989 B08064.15;32031 B08064.16;33739 B08064.21;33830 B08064.22;34285 B08064.23;34390 B08064.24;34520 B08064.29;34592 B08064.30;34634 B08064.31;34684 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-352221) 33554432, degreeTerms% "07005 1;07008 -1;18602 -1;18823 -1;19723 -1;19893 -1;22881 -1;23165 -1;23417 -1;23480 -1;26272 -1;26424 -1;27193 -1;27288 -1;30709 -1;30747 -1;31245 -1;31291 -1;28774 -1;28918 -1;29490 -1;29659 -1;31591 -1;31626 -1;31989 -1;32031 -1;33739 -1;33830 -1;34285 -1;34390 -1;34520 -1;34592 -1;34634 -1;34684 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1126887) 67108864, degreeTerms% "07005 1;07007 -1;22027 -1;22482 -1;24411 -1;24453 -1;26272 -2;26424 -2;27193 -2;27288 -2;30709 -1;30747 -1;31245 -1;31291 -1;32465 -1;32523 -1;33015 -1;33084 -1;33739 -2;33830 -2;34285 -2;34390 -2;34520 -1;34592 -1;34634 -1;34684 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07007 B08064.0;22027 B08064.95;22482 B08064.72;24411 B08064.86;24453 B08064.117;26272 B08064.93;26424 B08064.74;27193 B08064.87;27288 B08064.75;26272 B08064.96;26424 B08064.76;27193 B08064.88;27288 B08064.77;30709 B08064.94;30747 B08064.78;31245 B08064.89;31291 B08064.79;32465 B08064.17;32523 B08064.18;33015 B08064.19;33084 B08064.20;33739 B08064.21;33830 B08064.22;34285 B08064.23;34390 B08064.24;33739 B08064.25;33830 B08064.26;34285 B08064.27;34390 B08064.28;34520 B08064.29;34592 B08064.30;34634 B08064.31;34684 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6911) 524288, degreeTerms% "07005 1;07006 -1;25124 -1;25309 -1;25479 -1;25585 -1;28774 -2;28918 -2;29490 -2;29659 -2;31591 -1;31626 -1;31989 -1;32031 -1;32465 -1;32523 -1;33015 -1;33084 -1;33739 -2;33830 -2;34285 -2;34390 -2;34520 -1;34592 -1;34634 -1;34684 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07006 B08064.0;25124 B08064.1;25309 B08064.2;25479 B08064.3;25585 B08064.4;28774 B08064.5;28918 B08064.6;29490 B08064.7;29659 B08064.8;28774 B08064.9;28918 B08064.10;29490 B08064.11;29659 B08064.12;31591 B08064.13;31626 B08064.14;31989 B08064.15;32031 B08064.16;32465 B08064.17;32523 B08064.18;33015 B08064.19;33084 B08064.20;33739 B08064.21;33830 B08064.22;34285 B08064.23;34390 B08064.24;33739 B08064.25;33830 B08064.26;34285 B08064.27;34390 B08064.28;34520 B08064.29;34592 B08064.30;34634 B08064.31;34684 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5650923) 67108864, degreeTerms% "01373 1;01384 -1;04100 -1;04350 -1;07218 -1;07751 -1;05617 -2;06742 -2;09947 -2;10580 -2;08419 -1;09273 -1;11048 -1;11456 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01384 B08064.121;04100 B08064.122;04350 B08064.123;05617 B08064.124;06742 B08064.125;05617 B08064.126;06742 B08064.127;08419 B08064.128;09273 B08064.129;07218 B08064.130;07751 B08064.131;09947 B08064.132;10580 B08064.133;09947 B08064.134;10580 B08064.135;11048 B08064.136;11456 B08064.137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4421091) 67108864, degreeTerms% "01373 1;01380 -1;04246 -1;04350 -1;07566 -1;07751 -1;06299 -2;06742 -2;10309 -2;10580 -2;09126 -1;09273 -1;11231 -1;11456 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01380 B08064.121;04246 B08064.138;04350 B08064.123;06299 B08064.139;06742 B08064.125;06299 B08064.140;06742 B08064.127;09126 B08064.141;09273 B08064.129;07566 B08064.142;07751 B08064.131;10309 B08064.143;10580 B08064.133;10309 B08064.144;10580 B08064.135;11231 B08064.145;11456 B08064.137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2951517) 33554432, degreeTerms% "01373 1;01374 -1;07014 -1;07218 -1;07566 -1;07751 -1;09760 -2;09947 -2;10309 -2;10580 -2;10957 -1;11048 -1;11231 -1;11456 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01374 B08064.121;07014 B08064.146;07218 B08064.130;07566 B08064.142;07751 B08064.131;09760 B08064.147;09947 B08064.132;10309 B08064.143;10580 B08064.133;09760 B08064.148;09947 B08064.134;10309 B08064.144;10580 B08064.135;10957 B08064.149;11048 B08064.136;11231 B08064.145;11456 B08064.137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (829135) 33554432, degreeTerms% "01373 1;01376 -1;05045 -1;05617 -1;06299 -1;06742 -1;09760 -1;09947 -1;10309 -1;10580 -1;07471 -1;08419 -1;09126 -1;09273 -1;10957 -1;11048 -1;11231 -1;11456 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01376 B08064.150;05045 B08064.151;05617 B08064.124;06299 B08064.139;06742 B08064.125;07471 B08064.152;08419 B08064.128;09126 B08064.141;09273 B08064.129;09760 B08064.147;09947 B08064.132;10309 B08064.143;10580 B08064.133;10957 B08064.149;11048 B08064.136;11231 B08064.145;11456 B08064.137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (829135) 33554432, degreeTerms% "01373 1;01376 -1;05045 -1;05617 -1;06299 -1;06742 -1;09760 -1;09947 -1;10309 -1;10580 -1;07471 -1;08419 -1;09126 -1;09273 -1;10957 -1;11048 -1;11231 -1;11456 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1731773) 67108864, degreeTerms% "07011 1;07016 -1;16773 -1;17452 -1;18938 -1;20033 -1;19895 -1;20212 -1;23526 -1;23697 -1;24488 -2;25055 -2;25982 -2;28135 -2;27619 -2;28673 -2;32220 -2;32719 -2;28095 -1;34723 -1;30302 -1;34892 -1;34910 -1;34990 -1;35032 -1;35125 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07016 B08064.153;16773 B08064.154;17452 B08064.155;18938 B08064.156;20033 B08064.157;19895 B08064.158;20212 B08064.159;23526 B08064.160;23697 B08064.161;24488 B08064.162;25055 B08064.163;25982 B08064.164;28135 B08064.165;27619 B08064.166;28673 B08064.167;32220 B08064.168;32719 B08064.169;24488 B08064.170;25055 B08064.171;25982 B08064.172;28135 B08064.173;27619 B08064.174;28673 B08064.175;32220 B08064.176;32719 B08064.177;28095 B08064.178;34723 B08064.179;30302 B08064.180;34892 B08064.181;34910 B08064.182;34990 B08064.183;35032 B08064.184;35125 B08064.185"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-14182305) 67108864, degreeTerms% "07011 1;07015 -1;17025 -1;17452 -1;18962 -1;20033 -1;20103 -1;20212 -1;23648 -1;23697 -1;24696 -2;25055 -2;26061 -2;28135 -2;28442 -2;28673 -2;32587 -2;32719 -2;30397 -1;34723 -1;30492 -1;34892 -1;34948 -1;34990 -1;35074 -1;35125 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07015 B08064.153;17025 B08064.186;17452 B08064.155;18962 B08064.187;20033 B08064.157;20103 B08064.188;20212 B08064.159;23648 B08064.189;23697 B08064.161;24696 B08064.190;25055 B08064.163;26061 B08064.191;28135 B08064.165;28442 B08064.192;28673 B08064.167;32587 B08064.193;32719 B08064.169;24696 B08064.194;25055 B08064.171;26061 B08064.195;28135 B08064.173;28442 B08064.196;28673 B08064.175;32587 B08064.197;32719 B08064.177;30397 B08064.198;34723 B08064.179;30492 B08064.199;34892 B08064.181;34948 B08064.200;34990 B08064.183;35074 B08064.201;35125 B08064.185"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1514555) 67108864, degreeTerms% "07011 1;07014 -1;17653 -1;18938 -1;18962 -1;20033 -1;23482 -1;23526 -1;23648 -1;23697 -1;19017 -2;25982 -2;26061 -2;28135 -2;32128 -2;32220 -2;32587 -2;32719 -2;20806 -1;30302 -1;30492 -1;34892 -1;33116 -1;35032 -1;35074 -1;35125 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07014 B08064.153;17653 B08064.202;18938 B08064.156;18962 B08064.187;20033 B08064.157;23482 B08064.203;23526 B08064.160;23648 B08064.189;23697 B08064.161;19017 B08064.204;25982 B08064.164;26061 B08064.191;28135 B08064.165;32128 B08064.205;32220 B08064.168;32587 B08064.193;32719 B08064.169;19017 B08064.206;25982 B08064.172;26061 B08064.195;28135 B08064.173;32128 B08064.207;32220 B08064.176;32587 B08064.197;32719 B08064.177;20806 B08064.208;30302 B08064.180;30492 B08064.199;34892 B08064.181;33116 B08064.209;35032 B08064.184;35074 B08064.201;35125 B08064.185"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3633999) 67108864, degreeTerms% "07011 1;07013 -1;18934 -1;19895 -1;20103 -1;20212 -1;23482 -1;23526 -1;23648 -1;23697 -1;27456 -2;27619 -2;28442 -2;28673 -2;32128 -2;32220 -2;32587 -2;32719 -2;29675 -1;34910 -1;34948 -1;34990 -1;33116 -1;35032 -1;35074 -1;35125 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07013 B08064.153;18934 B08064.210;19895 B08064.158;20103 B08064.188;20212 B08064.159;23482 B08064.203;23526 B08064.160;23648 B08064.189;23697 B08064.161;27456 B08064.211;27619 B08064.166;28442 B08064.192;28673 B08064.167;32128 B08064.205;32220 B08064.168;32587 B08064.193;32719 B08064.169;27456 B08064.212;27619 B08064.174;28442 B08064.196;28673 B08064.175;32128 B08064.207;32220 B08064.176;32587 B08064.197;32719 B08064.177;29675 B08064.213;34910 B08064.182;34948 B08064.200;34990 B08064.183;33116 B08064.209;35032 B08064.184;35074 B08064.201;35125 B08064.185"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (137181) 33554432, degreeTerms% "07011 1;07012 -1;18073 -1;24488 -1;24696 -1;25055 -1;19017 -1;25982 -1;26061 -1;28135 -1;27456 -1;27619 -1;28442 -1;28673 -1;32128 -1;32220 -1;32587 -1;32719 -1;20010 -1;28095 -1;30397 -1;34723 -1;20806 -1;30302 -1;30492 -1;34892 -1;29675 -1;34910 -1;34948 -1;34990 -1;33116 -1;35032 -1;35074 -1;35125 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07012 B08064.214;18073 B08064.215;24488 B08064.162;24696 B08064.190;25055 B08064.163;19017 B08064.204;25982 B08064.164;26061 B08064.191;28135 B08064.165;27456 B08064.211;27619 B08064.166;28442 B08064.192;28673 B08064.167;32128 B08064.205;32220 B08064.168;32587 B08064.193;32719 B08064.169;20010 B08064.216;28095 B08064.178;30397 B08064.198;34723 B08064.179;20806 B08064.208;30302 B08064.180;30492 B08064.199;34892 B08064.181;29675 B08064.213;34910 B08064.182;34948 B08064.200;34990 B08064.183;33116 B08064.209;35032 B08064.184;35074 B08064.201;35125 B08064.185"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (137181) 33554432, degreeTerms% "07011 1;07012 -1;18073 -1;24488 -1;24696 -1;25055 -1;19017 -1;25982 -1;26061 -1;28135 -1;27456 -1;27619 -1;28442 -1;28673 -1;32128 -1;32220 -1;32587 -1;32719 -1;20010 -1;28095 -1;30397 -1;34723 -1;20806 -1;30302 -1;30492 -1;34892 -1;29675 -1;34910 -1;34948 -1;34990 -1;33116 -1;35032 -1;35074 -1;35125 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-575237) 8388608, degreeTerms% "01310 1;01325 -1;04081 -1;04331 -1;07230 -1;07758 -1;05512 -1;06676 -1;09870 -1;10489 -1;05554 -1;06717 -1;09912 -1;10538 -1;08358 -1;09231 -1;11009 -1;11435 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01325 B08064.121;04081 B08064.122;04331 B08064.123;05512 B08064.124;06676 B08064.125;05554 B08064.126;06717 B08064.127;08358 B08064.128;09231 B08064.129;07230 B08064.130;07758 B08064.131;09870 B08064.132;10489 B08064.133;09912 B08064.134;10538 B08064.135;11009 B08064.136;11435 B08064.137"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1965815) 67108864, degreeTerms% "01310 1;01320 -1;04223 -1;04331 -1;07573 -1;07758 -1;06222 -1;06676 -1;10283 -1;10489 -1;06264 -1;06717 -1;10315 -1;10538 -1;09100 -1;09231 -1;11210 -1;11435 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01320 B08064.121;04223 B08064.138;04331 B08064.123;06222 B08064.139;06676 B08064.125;06264 B08064.140;06717 B08064.127;09100 B08064.141;09231 B08064.129;07573 B08064.142;07758 B08064.131;10283 B08064.143;10489 B08064.133;10315 B08064.217;10538 B08064.135;11210 B08064.145;11435 B08064.137"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1058139) 33554432, degreeTerms% "01310 1;01311 -1;07021 -1;07230 -1;07573 -1;07758 -1;09749 -1;09870 -1;10283 -1;10489 -1;09766 -1;09912 -1;10315 -1;10538 -1;10940 -1;11009 -1;11210 -1;11435 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01311 B08064.121;07021 B08064.146;07230 B08064.130;07573 B08064.142;07758 B08064.131;09749 B08064.147;09870 B08064.132;10283 B08064.143;10489 B08064.133;09766 B08064.218;09912 B08064.134;10315 B08064.217;10538 B08064.135;10940 B08064.149;11009 B08064.136;11210 B08064.145;11435 B08064.137"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3133191) 33554432, degreeTerms% "01310 1;01316 -1;05002 -1;05512 -1;06222 -1;06676 -1;09749 -1;09870 -1;10283 -1;10489 -1;07434 -1;08358 -1;09100 -1;09231 -1;10940 -1;11009 -1;11210 -1;11435 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01316 B08064.121;05002 B08064.151;05512 B08064.124;06222 B08064.139;06676 B08064.125;07434 B08064.152;08358 B08064.128;09100 B08064.141;09231 B08064.129;09749 B08064.147;09870 B08064.132;10283 B08064.143;10489 B08064.133;10940 B08064.149;11009 B08064.136;11210 B08064.145;11435 B08064.137"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6981801) 67108864, degreeTerms% "01310 1;01313 -1;05020 -1;05554 -1;06264 -1;06717 -1;09766 -1;09912 -1;10315 -1;10538 -1;07434 -1;08358 -1;09100 -1;09231 -1;10940 -1;11009 -1;11210 -1;11435 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01313 B08064.121;05020 B08064.219;05554 B08064.126;06264 B08064.140;06717 B08064.127;07434 B08064.152;08358 B08064.128;09100 B08064.141;09231 B08064.129;09766 B08064.218;09912 B08064.134;10315 B08064.217;10538 B08064.135;10940 B08064.149;11009 B08064.136;11210 B08064.145;11435 B08064.137"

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
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4477615) 67108864, degreeTerms% "07017 1;07023 -1;16774 -1;17453 -1;18941 -1;20035 -1;19897 -1;20213 -1;23528 -1;23698 -1;24481 -1;25056 -1;25985 -1;28137 -1;27613 -1;28665 -1;32221 -1;32720 -1;24489 -1;25057 -1;25986 -1;28138 -1;27620 -1;28674 -1;32222 -1;32721 -1;28080 -1;34724 -1;30305 -1;34893 -1;34911 -1;34991 -1;35033 -1;35126 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07023 B08064.153;16774 B08064.154;17453 B08064.155;18941 B08064.156;20035 B08064.157;19897 B08064.158;20213 B08064.159;23528 B08064.160;23698 B08064.161;24481 B08064.162;25056 B08064.163;25985 B08064.164;28137 B08064.165;27613 B08064.220;28665 B08064.167;32221 B08064.168;32720 B08064.169;24489 B08064.170;25057 B08064.171;25986 B08064.172;28138 B08064.173;27620 B08064.174;28674 B08064.175;32222 B08064.176;32721 B08064.177;28080 B08064.178;34724 B08064.179;30305 B08064.180;34893 B08064.181;34911 B08064.182;34991 B08064.183;35033 B08064.184;35126 B08064.185"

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
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-9474313) 33554432, degreeTerms% "07017 1;07022 -1;17026 -1;17453 -1;18967 -1;20035 -1;20104 -1;20213 -1;23649 -1;23698 -1;24697 -1;25056 -1;26067 -1;28137 -1;28434 -1;28665 -1;32588 -1;32720 -1;24698 -1;25057 -1;26069 -1;28138 -1;28443 -1;28674 -1;32589 -1;32721 -1;30400 -1;34724 -1;30496 -1;34893 -1;34949 -1;34991 -1;35075 -1;35126 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07022 B08064.153;17026 B08064.186;17453 B08064.155;18967 B08064.187;20035 B08064.157;20104 B08064.188;20213 B08064.159;23649 B08064.189;23698 B08064.161;24697 B08064.190;25056 B08064.163;26067 B08064.191;28137 B08064.165;28434 B08064.192;28665 B08064.167;32588 B08064.193;32720 B08064.169;24698 B08064.194;25057 B08064.171;26069 B08064.195;28138 B08064.173;28443 B08064.196;28674 B08064.175;32589 B08064.197;32721 B08064.177;30400 B08064.198;34724 B08064.179;30496 B08064.199;34893 B08064.181;34949 B08064.200;34991 B08064.183;35075 B08064.201;35126 B08064.185"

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
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (389187) 16777216, degreeTerms% "07017 1;07021 -1;17655 -1;18941 -1;18967 -1;20035 -1;23483 -1;23528 -1;23649 -1;23698 -1;19020 -1;25985 -1;26067 -1;28137 -1;32129 -1;32221 -1;32588 -1;32720 -1;19023 -1;25986 -1;26069 -1;28138 -1;32130 -1;32222 -1;32589 -1;32721 -1;20809 -1;30305 -1;30496 -1;34893 -1;33101 -1;35033 -1;35075 -1;35126 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07021 B08064.153;17655 B08064.202;18941 B08064.156;18967 B08064.187;20035 B08064.157;23483 B08064.203;23528 B08064.160;23649 B08064.189;23698 B08064.161;19020 B08064.204;25985 B08064.164;26067 B08064.191;28137 B08064.165;32129 B08064.205;32221 B08064.168;32588 B08064.193;32720 B08064.169;19023 B08064.206;25986 B08064.172;26069 B08064.195;28138 B08064.173;32130 B08064.207;32222 B08064.176;32589 B08064.197;32721 B08064.177;20809 B08064.208;30305 B08064.180;30496 B08064.199;34893 B08064.181;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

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
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (74765) 2097152, degreeTerms% "07017 1;07020 -1;18931 -1;19897 -1;20104 -1;20213 -1;23483 -1;23528 -1;23649 -1;23698 -1;27446 -1;27613 -1;28434 -1;28665 -1;32129 -1;32221 -1;32588 -1;32720 -1;27450 -1;27620 -1;28443 -1;28674 -1;32130 -1;32222 -1;32589 -1;32721 -1;29668 -1;34911 -1;34949 -1;34991 -1;33101 -1;35033 -1;35075 -1;35126 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07020 B08064.153;18931 B08064.210;19897 B08064.158;20104 B08064.188;20213 B08064.159;23483 B08064.203;23528 B08064.160;23649 B08064.189;23698 B08064.161;27446 B08064.211;27613 B08064.220;28434 B08064.192;28665 B08064.167;32129 B08064.205;32221 B08064.168;32588 B08064.193;32720 B08064.169;27450 B08064.212;27620 B08064.174;28443 B08064.196;28674 B08064.175;32130 B08064.207;32222 B08064.176;32589 B08064.197;32721 B08064.177;29668 B08064.221;34911 B08064.182;34949 B08064.200;34991 B08064.183;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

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
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1823321) 16777216, degreeTerms% "07017 1;07019 -1;18058 -1;24481 -1;24697 -1;25056 -1;19020 -1;25985 -1;26067 -1;28137 -1;27446 -1;27613 -1;28434 -1;28665 -1;32129 -1;32221 -1;32588 -1;32720 -1;20002 -1;28080 -1;30400 -1;34724 -1;20809 -1;30305 -1;30496 -1;34893 -1;29668 -1;34911 -1;34949 -1;34991 -1;33101 -1;35033 -1;35075 -1;35126 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07019 B08064.153;18058 B08064.215;24481 B08064.162;24697 B08064.190;25056 B08064.163;19020 B08064.204;25985 B08064.164;26067 B08064.191;28137 B08064.165;27446 B08064.211;27613 B08064.220;28434 B08064.192;28665 B08064.167;32129 B08064.205;32221 B08064.168;32588 B08064.193;32720 B08064.169;20002 B08064.216;28080 B08064.178;30400 B08064.198;34724 B08064.179;20809 B08064.208;30305 B08064.180;30496 B08064.199;34893 B08064.181;29668 B08064.221;34911 B08064.182;34949 B08064.200;34991 B08064.183;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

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
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (796829) 16777216, degreeTerms% "07017 1;07018 -1;18075 -1;24489 -1;24698 -1;25057 -1;19023 -1;25986 -1;26069 -1;28138 -1;27450 -1;27620 -1;28443 -1;28674 -1;32130 -1;32222 -1;32589 -1;32721 -1;20002 -1;28080 -1;30400 -1;34724 -1;20809 -1;30305 -1;30496 -1;34893 -1;29668 -1;34911 -1;34949 -1;34991 -1;33101 -1;35033 -1;35075 -1;35126 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07018 B08064.153;18075 B08064.222;24489 B08064.170;24698 B08064.194;25057 B08064.171;19023 B08064.206;25986 B08064.172;26069 B08064.195;28138 B08064.173;27450 B08064.212;27620 B08064.174;28443 B08064.196;28674 B08064.175;32130 B08064.207;32222 B08064.176;32589 B08064.197;32721 B08064.177;20002 B08064.216;28080 B08064.178;30400 B08064.198;34724 B08064.179;20809 B08064.208;30305 B08064.180;30496 B08064.199;34893 B08064.181;29668 B08064.221;34911 B08064.182;34949 B08064.200;34991 B08064.183;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-31817) 33554432, degreeTerms% "01389 1;01404 -1;04111 -1;04355 -1;07237 -1;07771 -1;05624 -1;06748 -1;09968 -1;10608 -1;05638 -1;06755 -1;09975 -1;10615 -1;08432 -1;09292 -1;11059 -1;11462 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01404 B08064.121;04111 B08064.122;04355 B08064.123;05624 B08064.124;06748 B08064.125;05638 B08064.126;06755 B08064.127;08432 B08064.128;09292 B08064.129;07237 B08064.130;07771 B08064.131;09968 B08064.132;10608 B08064.133;09975 B08064.134;10615 B08064.135;11059 B08064.136;11462 B08064.137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (5732867) 67108864, degreeTerms% "01389 1;01399 -1;04240 -1;04355 -1;07584 -1;07771 -1;06306 -1;06748 -1;10328 -1;10608 -1;06320 -1;06755 -1;10335 -1;10615 -1;09136 -1;09292 -1;11237 -1;11462 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01399 B08064.121;04240 B08064.223;04355 B08064.123;06306 B08064.139;06748 B08064.125;06320 B08064.140;06755 B08064.127;09136 B08064.141;09292 B08064.129;07584 B08064.142;07771 B08064.131;10328 B08064.143;10608 B08064.133;10335 B08064.144;10615 B08064.135;11237 B08064.145;11462 B08064.137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3183663) 33554432, degreeTerms% "01389 1;01390 -1;07028 -1;07237 -1;07584 -1;07771 -1;09772 -1;09968 -1;10328 -1;10608 -1;09776 -1;09975 -1;10335 -1;10615 -1;10968 -1;11059 -1;11237 -1;11462 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01390 B08064.121;07028 B08064.146;07237 B08064.130;07584 B08064.142;07771 B08064.131;09772 B08064.147;09968 B08064.132;10328 B08064.143;10608 B08064.133;09776 B08064.148;09975 B08064.134;10335 B08064.144;10615 B08064.135;10968 B08064.149;11059 B08064.136;11237 B08064.145;11462 B08064.137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2553659) 67108864, degreeTerms% "01389 1;01395 -1;05032 -1;05624 -1;06306 -1;06748 -1;09772 -1;09968 -1;10328 -1;10608 -1;07465 -1;08432 -1;09136 -1;09292 -1;10968 -1;11059 -1;11237 -1;11462 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01395 B08064.121;05032 B08064.224;05624 B08064.124;06306 B08064.139;06748 B08064.125;07465 B08064.152;08432 B08064.128;09136 B08064.141;09292 B08064.129;09772 B08064.147;09968 B08064.132;10328 B08064.143;10608 B08064.133;10968 B08064.149;11059 B08064.136;11237 B08064.145;11462 B08064.137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4263395) 67108864, degreeTerms% "01389 1;01392 -1;05056 -1;05638 -1;06320 -1;06755 -1;09776 -1;09975 -1;10335 -1;10615 -1;07465 -1;08432 -1;09136 -1;09292 -1;10968 -1;11059 -1;11237 -1;11462 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01392 B08064.121;05056 B08064.219;05638 B08064.126;06320 B08064.140;06755 B08064.127;07465 B08064.152;08432 B08064.128;09136 B08064.141;09292 B08064.129;09776 B08064.148;09975 B08064.134;10335 B08064.144;10615 B08064.135;10968 B08064.149;11059 B08064.136;11237 B08064.145;11462 B08064.137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-171171) 16777216, degreeTerms% "07024 1;07030 -1;16776 -1;17454 -1;18943 -1;20037 -1;19898 -1;20215 -1;23529 -1;23700 -1;24491 -1;25058 -1;25988 -1;28140 -1;27621 -1;28676 -1;32223 -1;32723 -1;24493 -1;25059 -1;25990 -1;28141 -1;27622 -1;28677 -1;32224 -1;32724 -1;28092 -1;34727 -1;30307 -1;34894 -1;34914 -1;34992 -1;35034 -1;35127 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07030 B08064.153;16776 B08064.154;17454 B08064.155;18943 B08064.156;20037 B08064.157;19898 B08064.158;20215 B08064.159;23529 B08064.160;23700 B08064.161;24491 B08064.162;25058 B08064.163;25988 B08064.164;28140 B08064.165;27621 B08064.166;28676 B08064.167;32223 B08064.168;32723 B08064.169;24493 B08064.170;25059 B08064.171;25990 B08064.172;28141 B08064.173;27622 B08064.174;28677 B08064.175;32224 B08064.176;32724 B08064.177;28092 B08064.178;34727 B08064.179;30307 B08064.180;34894 B08064.181;34914 B08064.182;34992 B08064.183;35034 B08064.184;35127 B08064.185"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-12957839) 67108864, degreeTerms% "07024 1;07029 -1;17017 -1;17454 -1;18965 -1;20037 -1;20106 -1;20215 -1;23651 -1;23700 -1;24678 -1;25058 -1;26064 -1;28140 -1;28445 -1;28676 -1;32591 -1;32723 -1;24691 -1;25059 -1;26065 -1;28141 -1;28446 -1;28677 -1;32592 -1;32724 -1;30399 -1;34727 -1;30495 -1;34894 -1;34950 -1;34992 -1;35076 -1;35127 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07029 B08064.153;17017 B08064.186;17454 B08064.155;18965 B08064.187;20037 B08064.157;20106 B08064.188;20215 B08064.159;23651 B08064.189;23700 B08064.161;24678 B08064.190;25058 B08064.163;26064 B08064.191;28140 B08064.165;28445 B08064.192;28676 B08064.167;32591 B08064.193;32723 B08064.169;24691 B08064.194;25059 B08064.171;26065 B08064.195;28141 B08064.173;28446 B08064.196;28677 B08064.175;32592 B08064.197;32724 B08064.177;30399 B08064.198;34727 B08064.179;30495 B08064.199;34894 B08064.181;34950 B08064.200;34992 B08064.183;35076 B08064.201;35127 B08064.185"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2202613) 33554432, degreeTerms% "07024 1;07028 -1;17656 -1;18943 -1;18965 -1;20037 -1;23484 -1;23529 -1;23651 -1;23700 -1;19021 -1;25988 -1;26064 -1;28140 -1;32131 -1;32223 -1;32591 -1;32723 -1;19024 -1;25990 -1;26065 -1;28141 -1;32132 -1;32224 -1;32592 -1;32724 -1;20811 -1;30307 -1;30495 -1;34894 -1;33107 -1;35034 -1;35076 -1;35127 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07028 B08064.153;17656 B08064.202;18943 B08064.156;18965 B08064.187;20037 B08064.157;23484 B08064.203;23529 B08064.160;23651 B08064.189;23700 B08064.161;19021 B08064.204;25988 B08064.164;26064 B08064.191;28140 B08064.165;32131 B08064.205;32223 B08064.168;32591 B08064.193;32723 B08064.169;19024 B08064.206;25990 B08064.172;26065 B08064.195;28141 B08064.173;32132 B08064.207;32224 B08064.176;32592 B08064.197;32724 B08064.177;20811 B08064.208;30307 B08064.180;30495 B08064.199;34894 B08064.181;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-212519) 16777216, degreeTerms% "07024 1;07027 -1;18935 -1;19898 -1;20106 -1;20215 -1;23484 -1;23529 -1;23651 -1;23700 -1;27455 -1;27621 -1;28445 -1;28676 -1;32131 -1;32223 -1;32591 -1;32723 -1;27459 -1;27622 -1;28446 -1;28677 -1;32132 -1;32224 -1;32592 -1;32724 -1;29672 -1;34914 -1;34950 -1;34992 -1;33107 -1;35034 -1;35076 -1;35127 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07027 B08064.153;18935 B08064.210;19898 B08064.158;20106 B08064.188;20215 B08064.159;23484 B08064.203;23529 B08064.160;23651 B08064.189;23700 B08064.161;27455 B08064.225;27621 B08064.166;28445 B08064.192;28676 B08064.167;32131 B08064.205;32223 B08064.168;32591 B08064.193;32723 B08064.169;27459 B08064.212;27622 B08064.174;28446 B08064.196;28677 B08064.175;32132 B08064.207;32224 B08064.176;32592 B08064.197;32724 B08064.177;29672 B08064.213;34914 B08064.182;34950 B08064.200;34992 B08064.183;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1062659) 33554432, degreeTerms% "07024 1;07026 -1;18064 -1;24491 -1;24678 -1;25058 -1;19021 -1;25988 -1;26064 -1;28140 -1;27455 -1;27621 -1;28445 -1;28676 -1;32131 -1;32223 -1;32591 -1;32723 -1;20008 -1;28092 -1;30399 -1;34727 -1;20811 -1;30307 -1;30495 -1;34894 -1;29672 -1;34914 -1;34950 -1;34992 -1;33107 -1;35034 -1;35076 -1;35127 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07026 B08064.153;18064 B08064.215;24491 B08064.162;24678 B08064.190;25058 B08064.163;19021 B08064.204;25988 B08064.164;26064 B08064.191;28140 B08064.165;27455 B08064.225;27621 B08064.166;28445 B08064.192;28676 B08064.167;32131 B08064.205;32223 B08064.168;32591 B08064.193;32723 B08064.169;20008 B08064.216;28092 B08064.178;30399 B08064.198;34727 B08064.179;20811 B08064.208;30307 B08064.180;30495 B08064.199;34894 B08064.181;29672 B08064.213;34914 B08064.182;34950 B08064.200;34992 B08064.183;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3899507) 67108864, degreeTerms% "07024 1;07025 -1;18076 -1;24493 -1;24691 -1;25059 -1;19024 -1;25990 -1;26065 -1;28141 -1;27459 -1;27622 -1;28446 -1;28677 -1;32132 -1;32224 -1;32592 -1;32724 -1;20008 -1;28092 -1;30399 -1;34727 -1;20811 -1;30307 -1;30495 -1;34894 -1;29672 -1;34914 -1;34950 -1;34992 -1;33107 -1;35034 -1;35076 -1;35127 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07025 B08064.153;18076 B08064.222;24493 B08064.170;24691 B08064.194;25059 B08064.171;19024 B08064.206;25990 B08064.172;26065 B08064.195;28141 B08064.173;27459 B08064.212;27622 B08064.174;28446 B08064.196;28677 B08064.175;32132 B08064.207;32224 B08064.176;32592 B08064.197;32724 B08064.177;20008 B08064.216;28092 B08064.178;30399 B08064.198;34727 B08064.179;20811 B08064.208;30307 B08064.180;30495 B08064.199;34894 B08064.181;29672 B08064.213;34914 B08064.182;34950 B08064.200;34992 B08064.183;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4007991) 67108864, degreeTerms% "07031 1;07036 -1;16777 -1;17455 -1;18940 -1;20039 -1;19899 -1;20217 -1;23531 -1;23703 -1;24494 -2;25060 -2;25984 -2;28143 -2;27624 -2;28679 -2;32228 -2;32728 -2;28096 -1;34728 -1;30304 -1;34895 -1;34915 -1;34993 -1;35035 -1;35128 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07036 B08064.153;16777 B08064.154;17455 B08064.155;18940 B08064.156;20039 B08064.157;19899 B08064.158;20217 B08064.159;23531 B08064.160;23703 B08064.161;24494 B08064.162;25060 B08064.163;25984 B08064.164;28143 B08064.165;27624 B08064.166;28679 B08064.167;32228 B08064.168;32728 B08064.169;24494 B08064.170;25060 B08064.171;25984 B08064.172;28143 B08064.173;27624 B08064.174;28679 B08064.175;32228 B08064.176;32728 B08064.177;28096 B08064.178;34728 B08064.179;30304 B08064.180;34895 B08064.181;34915 B08064.182;34993 B08064.183;35035 B08064.184;35128 B08064.185"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-776737) 33554432, degreeTerms% "07031 1;07035 -1;17027 -1;17455 -1;18964 -1;20039 -1;20108 -1;20217 -1;23654 -1;23703 -1;24699 -2;25060 -2;26063 -2;28143 -2;28448 -2;28679 -2;32596 -2;32728 -2;30398 -1;34728 -1;30493 -1;34895 -1;34951 -1;34993 -1;35077 -1;35128 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07035 B08064.153;17027 B08064.186;17455 B08064.155;18964 B08064.187;20039 B08064.157;20108 B08064.188;20217 B08064.159;23654 B08064.189;23703 B08064.161;24699 B08064.190;25060 B08064.163;26063 B08064.191;28143 B08064.165;28448 B08064.192;28679 B08064.167;32596 B08064.193;32728 B08064.169;24699 B08064.194;25060 B08064.171;26063 B08064.195;28143 B08064.173;28448 B08064.196;28679 B08064.175;32596 B08064.197;32728 B08064.177;30398 B08064.198;34728 B08064.179;30493 B08064.199;34895 B08064.181;34951 B08064.200;34993 B08064.183;35077 B08064.201;35128 B08064.185"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1224519) 67108864, degreeTerms% "07031 1;07034 -1;17654 -1;18940 -1;18964 -1;20039 -1;23485 -1;23531 -1;23654 -1;23703 -1;19019 -2;25984 -2;26063 -2;28143 -2;32136 -2;32228 -2;32596 -2;32728 -2;20808 -1;30304 -1;30493 -1;34895 -1;33114 -1;35035 -1;35077 -1;35128 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07034 B08064.153;17654 B08064.202;18940 B08064.156;18964 B08064.187;20039 B08064.157;23485 B08064.203;23531 B08064.160;23654 B08064.189;23703 B08064.161;19019 B08064.204;25984 B08064.164;26063 B08064.191;28143 B08064.165;32136 B08064.205;32228 B08064.168;32596 B08064.193;32728 B08064.169;19019 B08064.206;25984 B08064.172;26063 B08064.195;28143 B08064.173;32136 B08064.207;32228 B08064.176;32596 B08064.197;32728 B08064.177;20808 B08064.208;30304 B08064.180;30493 B08064.199;34895 B08064.181;33114 B08064.209;35035 B08064.184;35077 B08064.201;35128 B08064.185"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2924927) 33554432, degreeTerms% "07031 1;07033 -1;18923 -1;19899 -1;20108 -1;20217 -1;23485 -1;23531 -1;23654 -1;23703 -1;27458 -2;27624 -2;28448 -2;28679 -2;32136 -2;32228 -2;32596 -2;32728 -2;29674 -1;34915 -1;34951 -1;34993 -1;33114 -1;35035 -1;35077 -1;35128 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07033 B08064.153;18923 B08064.210;19899 B08064.158;20108 B08064.188;20217 B08064.159;23485 B08064.203;23531 B08064.160;23654 B08064.189;23703 B08064.161;27458 B08064.211;27624 B08064.166;28448 B08064.192;28679 B08064.167;32136 B08064.205;32228 B08064.168;32596 B08064.193;32728 B08064.169;27458 B08064.212;27624 B08064.174;28448 B08064.196;28679 B08064.175;32136 B08064.207;32228 B08064.176;32596 B08064.197;32728 B08064.177;29674 B08064.213;34915 B08064.182;34951 B08064.200;34993 B08064.183;33114 B08064.209;35035 B08064.184;35077 B08064.201;35128 B08064.185"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (96483) 2097152, degreeTerms% "07031 1;07032 -1;18074 -1;24494 -1;24699 -1;25060 -1;19019 -1;25984 -1;26063 -1;28143 -1;27458 -1;27624 -1;28448 -1;28679 -1;32136 -1;32228 -1;32596 -1;32728 -1;20011 -1;28096 -1;30398 -1;34728 -1;20808 -1;30304 -1;30493 -1;34895 -1;29674 -1;34915 -1;34951 -1;34993 -1;33114 -1;35035 -1;35077 -1;35128 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07032 B08064.214;18074 B08064.215;24494 B08064.162;24699 B08064.190;25060 B08064.163;19019 B08064.204;25984 B08064.164;26063 B08064.191;28143 B08064.165;27458 B08064.211;27624 B08064.166;28448 B08064.192;28679 B08064.167;32136 B08064.205;32228 B08064.168;32596 B08064.193;32728 B08064.169;20011 B08064.216;28096 B08064.178;30398 B08064.198;34728 B08064.179;20808 B08064.208;30304 B08064.180;30493 B08064.199;34895 B08064.181;29674 B08064.213;34915 B08064.182;34951 B08064.200;34993 B08064.183;33114 B08064.209;35035 B08064.184;35077 B08064.201;35128 B08064.185"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (96483) 2097152, degreeTerms% "07031 1;07032 -1;18074 -1;24494 -1;24699 -1;25060 -1;19019 -1;25984 -1;26063 -1;28143 -1;27458 -1;27624 -1;28448 -1;28679 -1;32136 -1;32228 -1;32596 -1;32728 -1;20011 -1;28096 -1;30398 -1;34728 -1;20808 -1;30304 -1;30493 -1;34895 -1;29674 -1;34915 -1;34951 -1;34993 -1;33114 -1;35035 -1;35077 -1;35128 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6527921) 67108864, degreeTerms% "00474 1;00477 -1;01287 -1;01705 -1;02559 -1;03104 -1;02635 -1;03229 -1;03095 -1;03606 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00477 B08064.226;01287 B08064.227;02559 B08064.228;02635 B08064.229;03095 B08064.230;01705 B08064.231;03104 B08064.232;03229 B08064.233;03606 B08064.234"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08240
end
