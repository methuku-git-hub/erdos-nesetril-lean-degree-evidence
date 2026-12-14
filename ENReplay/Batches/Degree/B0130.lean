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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P058

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (6307755) 67108864, degreeTerms% "07064 1;07065 -1;18078 -1;24500 -1;24706 -1;25073 -1;19036 -1;26001 -1;26084 -1;28167 -1;27452 -1;27622 -1;28455 -1;28686 -1;32147 -1;32243 -1;32613 -1;32745 -1;20003 -1;28081 -1;30404 -1;34736 -1;20813 -1;30310 -1;30501 -1;34900 -1;29666 -1;34922 -1;34956 -1;34998 -1;33100 -1;35040 -1;35082 -1;35133 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07065 B08256.46;18078 B08256.109;24500 B08256.63;24706 B08256.87;25073 B08256.64;19036 B08256.99;26001 B08256.65;26084 B08256.88;28167 B08256.66;27452 B08256.105;27622 B08256.67;28455 B08256.89;28686 B08256.68;32147 B08256.100;32243 B08256.69;32613 B08256.90;32745 B08256.70;20003 B08256.108;28081 B08256.71;30404 B08256.91;34736 B08256.72;20813 B08256.101;30310 B08256.73;30501 B08256.92;34900 B08256.74;29666 B08256.106;34922 B08256.75;34956 B08256.93;34998 B08256.76;33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3682535) 33554432, degreeTerms% "00471 1;00472 -1;01424 -1;01701 -1;02630 -1;03099 -1;02779 -1;03225 -1;03221 -1;03604 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00472 B08256.0;01424 B08256.1;02630 B08256.2;02779 B08256.3;03221 B08256.132;01701 B08256.5;03099 B08256.6;03225 B08256.7;03604 B08256.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4408493) 67108864, degreeTerms% "00471 1;00475 -1;01282 -1;01701 -1;02555 -1;03099 -1;02626 -1;03225 -1;03090 -1;03604 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00475 B08256.0;01282 B08256.112;02555 B08256.11;02626 B08256.14;03090 B08256.12;01701 B08256.5;03099 B08256.6;03225 B08256.7;03604 B08256.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1049067) 33554432, degreeTerms% "00471 1;00482 -1;01275 -1;02630 -1;02555 -1;03099 -1;01695 -1;03221 -1;03090 -1;03604 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00482 B08256.133;01275 B08256.9;01695 B08256.134;02555 B08256.11;03090 B08256.12;02630 B08256.2;03221 B08256.132;03099 B08256.6;03604 B08256.8"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5251605) 67108864, degreeTerms% "00471 1;00480 -1;01412 -1;02779 -1;02626 -1;03225 -1;01695 -1;03221 -1;03090 -1;03604 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00480 B08256.0;01412 B08256.13;01695 B08256.134;02626 B08256.14;03090 B08256.12;02779 B08256.3;03221 B08256.132;03225 B08256.7;03604 B08256.8"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-24891) 2097152, degreeTerms% "01410 1;01425 -1;04117 -1;04361 -1;07278 -1;07844 -1;05645 -1;06767 -1;10031 -1;10706 -1;05680 -1;06794 -1;10045 -1;10720 -1;08466 -1;09346 -1;11066 -1;11469 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01425 B08256.9;04117 B08256.15;04361 B08256.16;05645 B08256.17;06767 B08256.18;05680 B08256.19;06794 B08256.20;08466 B08256.21;09346 B08256.22;07278 B08256.23;07844 B08256.24;10031 B08256.25;10706 B08256.26;10045 B08256.27;10720 B08256.28;11066 B08256.29;11469 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-153867) 33554432, degreeTerms% "01410 1;01420 -1;04211 -1;04361 -1;07598 -1;07844 -1;06334 -1;06767 -1;10375 -1;10706 -1;06383 -1;06794 -1;10401 -1;10720 -1;09155 -1;09346 -1;11244 -1;11469 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01420 B08256.9;04211 B08256.135;04361 B08256.16;06334 B08256.32;06767 B08256.18;06383 B08256.33;06794 B08256.20;09155 B08256.34;09346 B08256.22;07598 B08256.136;07844 B08256.24;10375 B08256.115;10706 B08256.26;10401 B08256.137;10720 B08256.28;11244 B08256.38;11469 B08256.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (200493) 67108864, degreeTerms% "01410 1;01411 -1;07075 -1;07278 -1;07598 -1;07844 -1;09763 -1;10031 -1;10375 -1;10706 -1;09794 -1;10045 -1;10401 -1;10720 -1;10959 -1;11066 -1;11244 -1;11469 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01411 B08256.9;07075 B08256.39;07278 B08256.23;07598 B08256.136;07844 B08256.24;09763 B08256.116;10031 B08256.25;10375 B08256.115;10706 B08256.26;09794 B08256.138;10045 B08256.27;10401 B08256.137;10720 B08256.28;10959 B08256.117;11066 B08256.29;11244 B08256.38;11469 B08256.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-560745) 16777216, degreeTerms% "01410 1;01416 -1;05014 -1;05645 -1;06334 -1;06767 -1;09763 -1;10031 -1;10375 -1;10706 -1;07441 -1;08466 -1;09155 -1;09346 -1;10959 -1;11066 -1;11244 -1;11469 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01416 B08256.9;05014 B08256.118;05645 B08256.17;06334 B08256.32;06767 B08256.18;07441 B08256.44;08466 B08256.21;09155 B08256.34;09346 B08256.22;09763 B08256.116;10031 B08256.25;10375 B08256.115;10706 B08256.26;10959 B08256.117;11066 B08256.29;11244 B08256.38;11469 B08256.30"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (182949) 8388608, degreeTerms% "01410 1;01413 -1;05063 -1;05680 -1;06383 -1;06794 -1;09794 -1;10045 -1;10401 -1;10720 -1;07441 -1;08466 -1;09155 -1;09346 -1;10959 -1;11066 -1;11244 -1;11469 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01413 B08256.9;05063 B08256.45;05680 B08256.19;06383 B08256.33;06794 B08256.20;07441 B08256.44;08466 B08256.21;09155 B08256.34;09346 B08256.22;09794 B08256.138;10045 B08256.27;10401 B08256.137;10720 B08256.28;10959 B08256.117;11066 B08256.29;11244 B08256.38;11469 B08256.30"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-308227) 16777216, degreeTerms% "07071 1;07077 -1;16787 -1;17461 -1;18960 -1;20057 -1;19901 -1;20229 -1;23539 -1;23717 -1;24506 -1;25075 -1;26021 -1;28175 -1;27626 -1;28694 -1;32244 -1;32753 -1;24513 -1;25080 -1;26026 -1;28180 -1;27631 -1;28699 -1;32250 -1;32759 -1;28090 -1;34746 -1;30320 -1;34901 -1;34923 -1;34999 -1;35041 -1;35134 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07077 B08256.46;16787 B08256.47;17461 B08256.48;18960 B08256.49;20057 B08256.50;19901 B08256.139;20229 B08256.52;23539 B08256.53;23717 B08256.54;24506 B08256.55;25075 B08256.56;26021 B08256.57;28175 B08256.58;27626 B08256.140;28694 B08256.60;32244 B08256.61;32753 B08256.62;24513 B08256.63;25080 B08256.64;26026 B08256.65;28180 B08256.66;27631 B08256.141;28699 B08256.68;32250 B08256.69;32759 B08256.70;28090 B08256.71;34746 B08256.72;30320 B08256.73;34901 B08256.74;34923 B08256.75;34999 B08256.76;35041 B08256.77;35134 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3172947) 67108864, degreeTerms% "07071 1;07076 -1;17014 -1;17461 -1;18977 -1;20057 -1;20109 -1;20229 -1;23655 -1;23717 -1;24675 -1;25075 -1;26085 -1;28175 -1;28463 -1;28694 -1;32621 -1;32753 -1;24690 -1;25080 -1;26091 -1;28180 -1;28468 -1;28699 -1;32627 -1;32759 -1;30406 -1;34746 -1;30510 -1;34901 -1;34957 -1;34999 -1;35083 -1;35134 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07076 B08256.46;17014 B08256.79;17461 B08256.48;18977 B08256.80;20057 B08256.50;20109 B08256.142;20229 B08256.52;23655 B08256.143;23717 B08256.54;24675 B08256.83;25075 B08256.56;26085 B08256.84;28175 B08256.58;28463 B08256.85;28694 B08256.60;32621 B08256.86;32753 B08256.62;24690 B08256.87;25080 B08256.64;26091 B08256.88;28180 B08256.66;28468 B08256.89;28699 B08256.68;32627 B08256.90;32759 B08256.70;30406 B08256.91;34746 B08256.72;30510 B08256.92;34901 B08256.74;34957 B08256.93;34999 B08256.76;35083 B08256.94;35134 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1426133) 33554432, degreeTerms% "07071 1;07075 -1;17665 -1;18960 -1;18977 -1;20057 -1;23493 -1;23539 -1;23655 -1;23717 -1;19043 -1;26021 -1;26085 -1;28175 -1;32142 -1;32244 -1;32621 -1;32753 -1;19052 -1;26026 -1;26091 -1;28180 -1;32148 -1;32250 -1;32627 -1;32759 -1;20821 -1;30320 -1;30510 -1;34901 -1;33103 -1;35041 -1;35083 -1;35134 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07075 B08256.46;17665 B08256.95;18960 B08256.49;18977 B08256.80;20057 B08256.50;23493 B08256.96;23539 B08256.53;23655 B08256.143;23717 B08256.54;19043 B08256.97;26021 B08256.57;26085 B08256.84;28175 B08256.58;32142 B08256.119;32244 B08256.61;32621 B08256.86;32753 B08256.62;19052 B08256.99;26026 B08256.65;26091 B08256.88;28180 B08256.66;32148 B08256.100;32250 B08256.69;32627 B08256.90;32759 B08256.70;20821 B08256.101;30320 B08256.73;30510 B08256.92;34901 B08256.74;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-31073) 16777216, degreeTerms% "07071 1;07074 -1;18936 -1;19901 -1;20109 -1;20229 -1;23493 -1;23539 -1;23655 -1;23717 -1;27449 -1;27626 -1;28463 -1;28694 -1;32142 -1;32244 -1;32621 -1;32753 -1;27464 -1;27631 -1;28468 -1;28699 -1;32148 -1;32250 -1;32627 -1;32759 -1;29669 -1;34923 -1;34957 -1;34999 -1;33103 -1;35041 -1;35083 -1;35134 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07074 B08256.46;18936 B08256.103;19901 B08256.139;20109 B08256.142;20229 B08256.52;23493 B08256.96;23539 B08256.53;23655 B08256.143;23717 B08256.54;27449 B08256.120;27626 B08256.140;28463 B08256.85;28694 B08256.60;32142 B08256.119;32244 B08256.61;32621 B08256.86;32753 B08256.62;27464 B08256.105;27631 B08256.141;28468 B08256.89;28699 B08256.68;32148 B08256.100;32250 B08256.69;32627 B08256.90;32759 B08256.70;29669 B08256.144;34923 B08256.75;34957 B08256.93;34999 B08256.76;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1276945) 8388608, degreeTerms% "07071 1;07073 -1;18062 -1;24506 -1;24675 -1;25075 -1;19043 -1;26021 -1;26085 -1;28175 -1;27449 -1;27626 -1;28463 -1;28694 -1;32142 -1;32244 -1;32621 -1;32753 -1;20004 -1;28090 -1;30406 -1;34746 -1;20821 -1;30320 -1;30510 -1;34901 -1;29669 -1;34923 -1;34957 -1;34999 -1;33103 -1;35041 -1;35083 -1;35134 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07073 B08256.46;18062 B08256.107;24506 B08256.55;24675 B08256.83;25075 B08256.56;19043 B08256.97;26021 B08256.57;26085 B08256.84;28175 B08256.58;27449 B08256.120;27626 B08256.140;28463 B08256.85;28694 B08256.60;32142 B08256.119;32244 B08256.61;32621 B08256.86;32753 B08256.62;20004 B08256.108;28090 B08256.71;30406 B08256.91;34746 B08256.72;20821 B08256.101;30320 B08256.73;30510 B08256.92;34901 B08256.74;29669 B08256.144;34923 B08256.75;34957 B08256.93;34999 B08256.76;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B08256.78"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1225263) 16777216, degreeTerms% "07071 1;07072 -1;18082 -1;24513 -1;24690 -1;25080 -1;19052 -1;26026 -1;26091 -1;28180 -1;27464 -1;27631 -1;28468 -1;28699 -1;32148 -1;32250 -1;32627 -1;32759 -1;20004 -1;28090 -1;30406 -1;34746 -1;20821 -1;30320 -1;30510 -1;34901 -1;29669 -1;34923 -1;34957 -1;34999 -1;33103 -1;35041 -1;35083 -1;35134 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07072 B08256.46;18082 B08256.109;24513 B08256.63;24690 B08256.87;25080 B08256.64;19052 B08256.99;26026 B08256.65;26091 B08256.88;28180 B08256.66;27464 B08256.105;27631 B08256.141;28468 B08256.89;28699 B08256.68;32148 B08256.100;32250 B08256.69;32627 B08256.90;32759 B08256.70;20004 B08256.108;28090 B08256.71;30406 B08256.91;34746 B08256.72;20821 B08256.101;30320 B08256.73;30510 B08256.92;34901 B08256.74;29669 B08256.144;34923 B08256.75;34957 B08256.93;34999 B08256.76;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B08256.78"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4540003) 33554432, degreeTerms% "00495 1;00499 -1;01441 -1;01717 -1;02706 -2;03136 -2;03237 -1;03620 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00499 B08256.0;01441 B08256.13;01717 B08256.10;02706 B08256.14;03136 B08256.12;02706 B08256.110;03136 B08256.4;03237 B08256.145;03620 B08256.8"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-13153723) 67108864, degreeTerms% "00495 1;00506 -1;01300 -1;01717 -1;02571 -2;03136 -2;03148 -1;03620 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00506 B08256.0;01300 B08256.9;01717 B08256.10;02571 B08256.11;03136 B08256.12;02571 B08256.2;03136 B08256.4;03148 B08256.6;03620 B08256.8"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5142437) 67108864, degreeTerms% "00495 1;00496 -1;01333 -1;02706 -1;02571 -1;03136 -1;01727 -1;03237 -1;03148 -1;03620 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00496 B08256.111;01333 B08256.112;02571 B08256.11;02706 B08256.14;03136 B08256.12;01727 B08256.146;03148 B08256.6;03237 B08256.145;03620 B08256.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5142437) 67108864, degreeTerms% "00495 1;00496 -1;01333 -1;02706 -1;02571 -1;03136 -1;01727 -1;03237 -1;03148 -1;03620 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1420645) 67108864, degreeTerms% "01431 1;01442 -1;04123 -1;04367 -1;07283 -1;07850 -1;05659 -2;06780 -2;10038 -2;10713 -2;08473 -1;09353 -1;11072 -1;11476 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01442 B08256.9;04123 B08256.15;04367 B08256.16;05659 B08256.17;06780 B08256.18;05659 B08256.19;06780 B08256.20;08473 B08256.21;09353 B08256.22;07283 B08256.23;07850 B08256.24;10038 B08256.25;10713 B08256.26;10038 B08256.27;10713 B08256.28;11072 B08256.29;11476 B08256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2124613) 67108864, degreeTerms% "01431 1;01438 -1;04218 -1;04367 -1;07604 -1;07850 -1;06348 -2;06780 -2;10382 -2;10713 -2;09162 -1;09353 -1;11251 -1;11476 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01438 B08256.9;04218 B08256.135;04367 B08256.16;06348 B08256.32;06780 B08256.18;06348 B08256.33;06780 B08256.20;09162 B08256.34;09353 B08256.22;07604 B08256.136;07850 B08256.24;10382 B08256.115;10713 B08256.26;10382 B08256.137;10713 B08256.28;11251 B08256.38;11476 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4553003) 67108864, degreeTerms% "01431 1;01432 -1;07081 -1;07283 -1;07604 -1;07850 -1;09790 -2;10038 -2;10382 -2;10713 -2;10965 -1;11072 -1;11251 -1;11476 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01432 B08256.9;07081 B08256.39;07283 B08256.23;07604 B08256.136;07850 B08256.24;09790 B08256.116;10038 B08256.25;10382 B08256.115;10713 B08256.26;09790 B08256.147;10038 B08256.27;10382 B08256.137;10713 B08256.28;10965 B08256.117;11072 B08256.29;11251 B08256.38;11476 B08256.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (74287) 8388608, degreeTerms% "01431 1;01434 -1;05039 -1;05659 -1;06348 -1;06780 -1;09790 -1;10038 -1;10382 -1;10713 -1;07454 -1;08473 -1;09162 -1;09353 -1;10965 -1;11072 -1;11251 -1;11476 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01434 B08256.113;05039 B08256.118;05659 B08256.17;06348 B08256.32;06780 B08256.18;07454 B08256.44;08473 B08256.21;09162 B08256.34;09353 B08256.22;09790 B08256.116;10038 B08256.25;10382 B08256.115;10713 B08256.26;10965 B08256.117;11072 B08256.29;11251 B08256.38;11476 B08256.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (74287) 8388608, degreeTerms% "01431 1;01434 -1;05039 -1;05659 -1;06348 -1;06780 -1;09790 -1;10038 -1;10382 -1;10713 -1;07454 -1;08473 -1;09162 -1;09353 -1;10965 -1;11072 -1;11251 -1;11476 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1189399) 33554432, degreeTerms% "07078 1;07083 -1;16788 -1;17462 -1;18961 -1;20058 -1;19902 -1;20230 -1;23540 -1;23718 -1;24508 -2;25077 -2;26023 -2;28176 -2;27627 -2;28695 -2;32245 -2;32754 -2;28091 -1;34747 -1;30321 -1;34902 -1;34924 -1;35000 -1;35042 -1;35135 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07083 B08256.46;16788 B08256.47;17462 B08256.48;18961 B08256.49;20058 B08256.50;19902 B08256.139;20230 B08256.52;23540 B08256.53;23718 B08256.54;24508 B08256.55;25077 B08256.56;26023 B08256.57;28176 B08256.58;27627 B08256.140;28695 B08256.60;32245 B08256.61;32754 B08256.62;24508 B08256.63;25077 B08256.64;26023 B08256.65;28176 B08256.66;27627 B08256.141;28695 B08256.68;32245 B08256.69;32754 B08256.70;28091 B08256.71;34747 B08256.72;30321 B08256.73;34902 B08256.74;34924 B08256.75;35000 B08256.76;35042 B08256.77;35135 B08256.78"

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
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5582437) 33554432, degreeTerms% "07078 1;07082 -1;17015 -1;17462 -1;18978 -1;20058 -1;20110 -1;20230 -1;23656 -1;23718 -1;24677 -2;25077 -2;26086 -2;28176 -2;28464 -2;28695 -2;32622 -2;32754 -2;30409 -1;34747 -1;30512 -1;34902 -1;34958 -1;35000 -1;35084 -1;35135 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07082 B08256.46;17015 B08256.79;17462 B08256.48;18978 B08256.80;20058 B08256.50;20110 B08256.142;20230 B08256.52;23656 B08256.143;23718 B08256.54;24677 B08256.83;25077 B08256.56;26086 B08256.84;28176 B08256.58;28464 B08256.85;28695 B08256.60;32622 B08256.86;32754 B08256.62;24677 B08256.87;25077 B08256.64;26086 B08256.88;28176 B08256.66;28464 B08256.89;28695 B08256.68;32622 B08256.90;32754 B08256.70;30409 B08256.91;34747 B08256.72;30512 B08256.92;34902 B08256.74;34958 B08256.93;35000 B08256.76;35084 B08256.94;35135 B08256.78"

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
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1946443) 16777216, degreeTerms% "07078 1;07081 -1;17666 -1;18961 -1;18978 -1;20058 -1;23494 -1;23540 -1;23656 -1;23718 -1;19046 -2;26023 -2;26086 -2;28176 -2;32144 -2;32245 -2;32622 -2;32754 -2;20822 -1;30321 -1;30512 -1;34902 -1;33104 -1;35042 -1;35084 -1;35135 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07081 B08256.46;17666 B08256.95;18961 B08256.49;18978 B08256.80;20058 B08256.50;23494 B08256.96;23540 B08256.53;23656 B08256.143;23718 B08256.54;19046 B08256.97;26023 B08256.57;26086 B08256.84;28176 B08256.58;32144 B08256.119;32245 B08256.61;32622 B08256.86;32754 B08256.62;19046 B08256.99;26023 B08256.65;26086 B08256.88;28176 B08256.66;32144 B08256.148;32245 B08256.69;32622 B08256.90;32754 B08256.70;20822 B08256.101;30321 B08256.73;30512 B08256.92;34902 B08256.74;33104 B08256.102;35042 B08256.77;35084 B08256.94;35135 B08256.78"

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
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (4974167) 67108864, degreeTerms% "07078 1;07080 -1;18937 -1;19902 -1;20110 -1;20230 -1;23494 -1;23540 -1;23656 -1;23718 -1;27454 -2;27627 -2;28464 -2;28695 -2;32144 -2;32245 -2;32622 -2;32754 -2;29670 -1;34924 -1;34958 -1;35000 -1;33104 -1;35042 -1;35084 -1;35135 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07080 B08256.46;18937 B08256.103;19902 B08256.139;20110 B08256.142;20230 B08256.52;23494 B08256.96;23540 B08256.53;23656 B08256.143;23718 B08256.54;27454 B08256.120;27627 B08256.140;28464 B08256.85;28695 B08256.60;32144 B08256.119;32245 B08256.61;32622 B08256.86;32754 B08256.62;27454 B08256.149;27627 B08256.141;28464 B08256.89;28695 B08256.68;32144 B08256.148;32245 B08256.69;32622 B08256.90;32754 B08256.70;29670 B08256.144;34924 B08256.75;34958 B08256.93;35000 B08256.76;33104 B08256.102;35042 B08256.77;35084 B08256.94;35135 B08256.78"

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
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-50185) 4194304, degreeTerms% "07078 1;07079 -1;18067 -1;24508 -1;24677 -1;25077 -1;19046 -1;26023 -1;26086 -1;28176 -1;27454 -1;27627 -1;28464 -1;28695 -1;32144 -1;32245 -1;32622 -1;32754 -1;20006 -1;28091 -1;30409 -1;34747 -1;20822 -1;30321 -1;30512 -1;34902 -1;29670 -1;34924 -1;34958 -1;35000 -1;33104 -1;35042 -1;35084 -1;35135 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07079 B08256.114;18067 B08256.107;24508 B08256.55;24677 B08256.83;25077 B08256.56;19046 B08256.97;26023 B08256.57;26086 B08256.84;28176 B08256.58;27454 B08256.120;27627 B08256.140;28464 B08256.85;28695 B08256.60;32144 B08256.119;32245 B08256.61;32622 B08256.86;32754 B08256.62;20006 B08256.108;28091 B08256.71;30409 B08256.91;34747 B08256.72;20822 B08256.101;30321 B08256.73;30512 B08256.92;34902 B08256.74;29670 B08256.144;34924 B08256.75;34958 B08256.93;35000 B08256.76;33104 B08256.102;35042 B08256.77;35084 B08256.94;35135 B08256.78"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-50185) 4194304, degreeTerms% "07078 1;07079 -1;18067 -1;24508 -1;24677 -1;25077 -1;19046 -1;26023 -1;26086 -1;28176 -1;27454 -1;27627 -1;28464 -1;28695 -1;32144 -1;32245 -1;32622 -1;32754 -1;20006 -1;28091 -1;30409 -1;34747 -1;20822 -1;30321 -1;30512 -1;34902 -1;29670 -1;34924 -1;34958 -1;35000 -1;33104 -1;35042 -1;35084 -1;35135 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7211361) 33554432, degreeTerms% "07084 1;07090 -1;16789 -1;17463 -1;18952 -1;20060 -1;19903 -1;20232 -1;23542 -1;23721 -1;24509 -1;25078 -1;26003 -1;28178 -1;27629 -1;28697 -1;32249 -1;32758 -1;24514 -1;25081 -1;26005 -1;28182 -1;27632 -1;28701 -1;32254 -1;32763 -1;28093 -1;34748 -1;30311 -1;34903 -1;34925 -1;35001 -1;35043 -1;35136 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07090 B08256.46;16789 B08256.47;17463 B08256.48;18952 B08256.49;20060 B08256.50;19903 B08256.139;20232 B08256.52;23542 B08256.53;23721 B08256.54;24509 B08256.55;25078 B08256.56;26003 B08256.57;28178 B08256.58;27629 B08256.140;28697 B08256.60;32249 B08256.61;32758 B08256.62;24514 B08256.63;25081 B08256.64;26005 B08256.65;28182 B08256.66;27632 B08256.141;28701 B08256.68;32254 B08256.69;32763 B08256.70;28093 B08256.71;34748 B08256.72;30311 B08256.73;34903 B08256.74;34925 B08256.75;35001 B08256.76;35043 B08256.77;35136 B08256.78"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-10267545) 67108864, degreeTerms% "07084 1;07089 -1;17020 -1;17463 -1;18974 -1;20060 -1;20113 -1;20232 -1;23660 -1;23721 -1;24681 -1;25078 -1;26079 -1;28178 -1;28466 -1;28697 -1;32626 -1;32758 -1;24694 -1;25081 -1;26080 -1;28182 -1;28470 -1;28701 -1;32631 -1;32763 -1;30403 -1;34748 -1;30500 -1;34903 -1;34959 -1;35001 -1;35085 -1;35136 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07089 B08256.46;17020 B08256.79;17463 B08256.48;18974 B08256.80;20060 B08256.50;20113 B08256.142;20232 B08256.52;23660 B08256.143;23721 B08256.54;24681 B08256.83;25078 B08256.56;26079 B08256.84;28178 B08256.58;28466 B08256.85;28697 B08256.60;32626 B08256.86;32758 B08256.62;24694 B08256.87;25081 B08256.64;26080 B08256.88;28182 B08256.66;28470 B08256.89;28701 B08256.68;32631 B08256.90;32763 B08256.70;30403 B08256.91;34748 B08256.72;30500 B08256.92;34903 B08256.74;34959 B08256.93;35001 B08256.76;35085 B08256.94;35136 B08256.78"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8953273) 33554432, degreeTerms% "07084 1;07088 -1;17660 -1;18952 -1;18974 -1;20060 -1;23495 -1;23542 -1;23660 -1;23721 -1;19034 -1;26003 -1;26079 -1;28178 -1;32146 -1;32249 -1;32626 -1;32758 -1;19037 -1;26005 -1;26080 -1;28182 -1;32150 -1;32254 -1;32631 -1;32763 -1;20814 -1;30311 -1;30500 -1;34903 -1;33106 -1;35043 -1;35085 -1;35136 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07088 B08256.46;17660 B08256.95;18952 B08256.49;18974 B08256.80;20060 B08256.50;23495 B08256.96;23542 B08256.53;23660 B08256.143;23721 B08256.54;19034 B08256.97;26003 B08256.57;26079 B08256.84;28178 B08256.58;32146 B08256.119;32249 B08256.61;32626 B08256.86;32758 B08256.62;19037 B08256.99;26005 B08256.65;26080 B08256.88;28182 B08256.66;32150 B08256.148;32254 B08256.69;32631 B08256.90;32763 B08256.70;20814 B08256.101;30311 B08256.73;30500 B08256.92;34903 B08256.74;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B08256.78"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3420167) 33554432, degreeTerms% "07084 1;07087 -1;18924 -1;19903 -1;20113 -1;20232 -1;23495 -1;23542 -1;23660 -1;23721 -1;27451 -1;27629 -1;28466 -1;28697 -1;32146 -1;32249 -1;32626 -1;32758 -1;27463 -1;27632 -1;28470 -1;28701 -1;32150 -1;32254 -1;32631 -1;32763 -1;29671 -1;34925 -1;34959 -1;35001 -1;33106 -1;35043 -1;35085 -1;35136 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07087 B08256.46;18924 B08256.103;19903 B08256.139;20113 B08256.142;20232 B08256.52;23495 B08256.96;23542 B08256.53;23660 B08256.143;23721 B08256.54;27451 B08256.120;27629 B08256.140;28466 B08256.85;28697 B08256.60;32146 B08256.119;32249 B08256.61;32626 B08256.86;32758 B08256.62;27463 B08256.149;27632 B08256.141;28470 B08256.89;28701 B08256.68;32150 B08256.148;32254 B08256.69;32631 B08256.90;32763 B08256.70;29671 B08256.144;34925 B08256.75;34959 B08256.93;35001 B08256.76;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B08256.78"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (7117345) 67108864, degreeTerms% "07084 1;07086 -1;18065 -1;24509 -1;24681 -1;25078 -1;19034 -1;26003 -1;26079 -1;28178 -1;27451 -1;27629 -1;28466 -1;28697 -1;32146 -1;32249 -1;32626 -1;32758 -1;20009 -1;28093 -1;30403 -1;34748 -1;20814 -1;30311 -1;30500 -1;34903 -1;29671 -1;34925 -1;34959 -1;35001 -1;33106 -1;35043 -1;35085 -1;35136 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07086 B08256.46;18065 B08256.107;24509 B08256.55;24681 B08256.83;25078 B08256.56;19034 B08256.97;26003 B08256.57;26079 B08256.84;28178 B08256.58;27451 B08256.120;27629 B08256.140;28466 B08256.85;28697 B08256.60;32146 B08256.119;32249 B08256.61;32626 B08256.86;32758 B08256.62;20009 B08256.108;28093 B08256.71;30403 B08256.91;34748 B08256.72;20814 B08256.101;30311 B08256.73;30500 B08256.92;34903 B08256.74;29671 B08256.144;34925 B08256.75;34959 B08256.93;35001 B08256.76;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B08256.78"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (7312361) 33554432, degreeTerms% "07084 1;07085 -1;18079 -1;24514 -1;24694 -1;25081 -1;19037 -1;26005 -1;26080 -1;28182 -1;27463 -1;27632 -1;28470 -1;28701 -1;32150 -1;32254 -1;32631 -1;32763 -1;20009 -1;28093 -1;30403 -1;34748 -1;20814 -1;30311 -1;30500 -1;34903 -1;29671 -1;34925 -1;34959 -1;35001 -1;33106 -1;35043 -1;35085 -1;35136 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07085 B08256.46;18079 B08256.109;24514 B08256.63;24694 B08256.87;25081 B08256.64;19037 B08256.99;26005 B08256.65;26080 B08256.88;28182 B08256.66;27463 B08256.149;27632 B08256.141;28470 B08256.89;28701 B08256.68;32150 B08256.148;32254 B08256.69;32631 B08256.90;32763 B08256.70;20009 B08256.108;28093 B08256.71;30403 B08256.91;34748 B08256.72;20814 B08256.101;30311 B08256.73;30500 B08256.92;34903 B08256.74;29671 B08256.144;34925 B08256.75;34959 B08256.93;35001 B08256.76;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B08256.78"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1639579) 33554432, degreeTerms% "07091 1;07096 -1;16790 -1;17464 -1;18949 -1;20063 -1;19901 -1;20235 -1;23545 -1;23727 -1;24515 -2;25083 -2;25999 -2;28187 -2;27631 -2;28706 -2;32264 -2;32773 -2;28098 -1;34749 -1;30309 -1;34904 -1;34926 -1;35002 -1;35044 -1;35137 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07096 B08256.46;16790 B08256.47;17464 B08256.48;18949 B08256.49;20063 B08256.50;19901 B08256.51;20235 B08256.52;23545 B08256.53;23727 B08256.54;24515 B08256.55;25083 B08256.56;25999 B08256.57;28187 B08256.58;27631 B08256.59;28706 B08256.60;32264 B08256.61;32773 B08256.62;24515 B08256.63;25083 B08256.64;25999 B08256.65;28187 B08256.66;27631 B08256.67;28706 B08256.68;32264 B08256.69;32773 B08256.70;28098 B08256.71;34749 B08256.72;30309 B08256.73;34904 B08256.74;34926 B08256.75;35002 B08256.76;35044 B08256.77;35137 B08256.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7157071) 67108864, degreeTerms% "07091 1;07095 -1;17031 -1;17464 -1;18973 -1;20063 -1;20115 -1;20235 -1;23664 -1;23727 -1;24708 -2;25083 -2;26078 -2;28187 -2;28475 -2;28706 -2;32641 -2;32773 -2;30402 -1;34749 -1;30498 -1;34904 -1;34960 -1;35002 -1;35086 -1;35137 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07095 B08256.46;17031 B08256.79;17464 B08256.48;18973 B08256.80;20063 B08256.50;20115 B08256.142;20235 B08256.52;23664 B08256.143;23727 B08256.54;24708 B08256.83;25083 B08256.56;26078 B08256.84;28187 B08256.58;28475 B08256.85;28706 B08256.60;32641 B08256.86;32773 B08256.62;24708 B08256.87;25083 B08256.64;26078 B08256.88;28187 B08256.66;28475 B08256.89;28706 B08256.68;32641 B08256.90;32773 B08256.70;30402 B08256.91;34749 B08256.72;30498 B08256.92;34904 B08256.74;34960 B08256.93;35002 B08256.76;35086 B08256.94;35137 B08256.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1143621) 67108864, degreeTerms% "07091 1;07094 -1;17657 -1;18949 -1;18973 -1;20063 -1;23497 -1;23545 -1;23664 -1;23727 -1;19032 -2;25999 -2;26078 -2;28187 -2;32153 -2;32264 -2;32641 -2;32773 -2;20812 -1;30309 -1;30498 -1;34904 -1;33113 -1;35044 -1;35086 -1;35137 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07094 B08256.46;17657 B08256.95;18949 B08256.49;18973 B08256.80;20063 B08256.50;23497 B08256.96;23545 B08256.53;23664 B08256.143;23727 B08256.54;19032 B08256.97;25999 B08256.57;26078 B08256.84;28187 B08256.58;32153 B08256.119;32264 B08256.61;32641 B08256.86;32773 B08256.62;19032 B08256.99;25999 B08256.65;26078 B08256.88;28187 B08256.66;32153 B08256.148;32264 B08256.69;32641 B08256.90;32773 B08256.70;20812 B08256.101;30309 B08256.73;30498 B08256.92;34904 B08256.74;33113 B08256.102;35044 B08256.77;35086 B08256.94;35137 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (393443) 4194304, degreeTerms% "07091 1;07093 -1;18920 -1;19901 -1;20115 -1;20235 -1;23497 -1;23545 -1;23664 -1;23727 -1;27461 -2;27631 -2;28475 -2;28706 -2;32153 -2;32264 -2;32641 -2;32773 -2;29673 -1;34926 -1;34960 -1;35002 -1;33113 -1;35044 -1;35086 -1;35137 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07093 B08256.46;18920 B08256.103;19901 B08256.51;20115 B08256.142;20235 B08256.52;23497 B08256.96;23545 B08256.53;23664 B08256.143;23727 B08256.54;27461 B08256.120;27631 B08256.59;28475 B08256.85;28706 B08256.60;32153 B08256.119;32264 B08256.61;32641 B08256.86;32773 B08256.62;27461 B08256.149;27631 B08256.67;28475 B08256.89;28706 B08256.68;32153 B08256.148;32264 B08256.69;32641 B08256.90;32773 B08256.70;29673 B08256.144;34926 B08256.75;34960 B08256.93;35002 B08256.76;33113 B08256.102;35044 B08256.77;35086 B08256.94;35137 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-449899) 8388608, degreeTerms% "07091 1;07092 -1;18077 -1;24515 -1;24708 -1;25083 -1;19032 -1;25999 -1;26078 -1;28187 -1;27461 -1;27631 -1;28475 -1;28706 -1;32153 -1;32264 -1;32641 -1;32773 -1;20012 -1;28098 -1;30402 -1;34749 -1;20812 -1;30309 -1;30498 -1;34904 -1;29673 -1;34926 -1;34960 -1;35002 -1;33113 -1;35044 -1;35086 -1;35137 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07092 B08256.114;18077 B08256.107;24515 B08256.55;24708 B08256.83;25083 B08256.56;19032 B08256.97;25999 B08256.57;26078 B08256.84;28187 B08256.58;27461 B08256.120;27631 B08256.59;28475 B08256.85;28706 B08256.60;32153 B08256.119;32264 B08256.61;32641 B08256.86;32773 B08256.62;20012 B08256.108;28098 B08256.71;30402 B08256.91;34749 B08256.72;20812 B08256.101;30309 B08256.73;30498 B08256.92;34904 B08256.74;29673 B08256.144;34926 B08256.75;34960 B08256.93;35002 B08256.76;33113 B08256.102;35044 B08256.77;35086 B08256.94;35137 B08256.78"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-449899) 8388608, degreeTerms% "07091 1;07092 -1;18077 -1;24515 -1;24708 -1;25083 -1;19032 -1;25999 -1;26078 -1;28187 -1;27461 -1;27631 -1;28475 -1;28706 -1;32153 -1;32264 -1;32641 -1;32773 -1;20012 -1;28098 -1;30402 -1;34749 -1;20812 -1;30309 -1;30498 -1;34904 -1;29673 -1;34926 -1;34960 -1;35002 -1;33113 -1;35044 -1;35086 -1;35137 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1580591) 33554432, degreeTerms% "00530 1;00534 -1;01457 -1;01755 -1;02800 -2;03281 -2;03531 -1;03648 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00534 B08256.150;01457 B08256.151;01755 B08256.152;02800 B08256.153;03281 B08256.154;02800 B08256.155;03281 B08256.156;03531 B08256.157;03648 B08256.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-39705) 2097152, degreeTerms% "00530 1;00537 -1;01453 -1;01755 -1;02795 -2;03281 -2;03527 -1;03648 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00537 B08256.150;01453 B08256.159;01755 B08256.152;02795 B08256.160;03281 B08256.154;02795 B08256.161;03281 B08256.156;03527 B08256.162;03648 B08256.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-141481) 8388608, degreeTerms% "00530 1;00531 -1;02208 -1;02800 -1;02795 -1;03281 -1;03265 -1;03531 -1;03527 -1;03648 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00531 B08256.163;02208 B08256.164;02795 B08256.160;02800 B08256.153;03281 B08256.154;03265 B08256.165;03527 B08256.162;03531 B08256.157;03648 B08256.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-141481) 8388608, degreeTerms% "00530 1;00531 -1;02208 -1;02800 -1;02795 -1;03281 -1;03265 -1;03531 -1;03527 -1;03648 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-198201) 33554432, degreeTerms% "01447 1;01458 -1;04128 -1;04373 -1;07299 -1;07869 -1;05687 -2;06812 -2;10053 -2;10728 -2;08479 -1;09359 -1;11302 -1;11637 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01458 B08256.159;04128 B08256.166;04373 B08256.167;05687 B08256.168;06812 B08256.169;05687 B08256.170;06812 B08256.171;08479 B08256.172;09359 B08256.173;07299 B08256.174;07869 B08256.175;10053 B08256.176;10728 B08256.177;10053 B08256.178;10728 B08256.179;11302 B08256.180;11637 B08256.181"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-948099) 67108864, degreeTerms% "01447 1;01454 -1;04256 -1;04373 -1;07629 -1;07869 -1;06404 -2;06812 -2;10413 -2;10728 -2;09179 -1;09359 -1;11482 -1;11637 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01454 B08256.159;04256 B08256.182;04373 B08256.167;06404 B08256.183;06812 B08256.169;06404 B08256.184;06812 B08256.171;09179 B08256.185;09359 B08256.173;07629 B08256.186;07869 B08256.175;10413 B08256.187;10728 B08256.177;10413 B08256.188;10728 B08256.179;11482 B08256.189;11637 B08256.181"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1836713) 67108864, degreeTerms% "01447 1;01448 -1;07100 -1;07299 -1;07629 -1;07869 -1;09801 -2;10053 -2;10413 -2;10728 -2;11077 -1;11302 -1;11482 -1;11637 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01448 B08256.159;07100 B08256.190;07299 B08256.174;07629 B08256.186;07869 B08256.175;09801 B08256.191;10053 B08256.176;10413 B08256.187;10728 B08256.177;09801 B08256.192;10053 B08256.178;10413 B08256.188;10728 B08256.179;11077 B08256.193;11302 B08256.180;11482 B08256.189;11637 B08256.181"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-134929) 67108864, degreeTerms% "01447 1;01450 -1;05263 -1;05687 -1;06404 -1;06812 -1;09801 -1;10053 -1;10413 -1;10728 -1;08393 -1;08479 -1;09179 -1;09359 -1;11077 -1;11302 -1;11482 -1;11637 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01450 B08256.194;05263 B08256.195;05687 B08256.168;06404 B08256.183;06812 B08256.169;08393 B08256.196;08479 B08256.172;09179 B08256.185;09359 B08256.173;09801 B08256.191;10053 B08256.176;10413 B08256.187;10728 B08256.177;11077 B08256.193;11302 B08256.180;11482 B08256.189;11637 B08256.181"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-134929) 67108864, degreeTerms% "01447 1;01450 -1;05263 -1;05687 -1;06404 -1;06812 -1;09801 -1;10053 -1;10413 -1;10728 -1;08393 -1;08479 -1;09179 -1;09359 -1;11077 -1;11302 -1;11482 -1;11637 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-619829) 67108864, degreeTerms% "07097 1;07102 -1;16791 -1;17465 -1;19422 -1;20064 -1;19904 -1;20236 -1;23547 -1;23728 -1;24516 -2;25086 -2;26569 -2;28190 -2;27635 -2;28709 -2;32265 -2;32774 -2;34685 -1;34750 -1;34871 -1;35169 -1;34969 -1;35225 -1;35325 -1;35437 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07102 B08256.197;16791 B08256.198;17465 B08256.199;19422 B08256.200;20064 B08256.201;19904 B08256.202;20236 B08256.203;23547 B08256.204;23728 B08256.205;24516 B08256.206;25086 B08256.207;26569 B08256.208;28190 B08256.209;27635 B08256.210;28709 B08256.211;32265 B08256.212;32774 B08256.213;24516 B08256.214;25086 B08256.215;26569 B08256.216;28190 B08256.217;27635 B08256.218;28709 B08256.219;32265 B08256.220;32774 B08256.221;34685 B08256.222;34750 B08256.223;34871 B08256.224;35169 B08256.225;34969 B08256.226;35225 B08256.227;35325 B08256.228;35437 B08256.229"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-797681) 67108864, degreeTerms% "07097 1;07101 -1;17032 -1;17465 -1;19453 -1;20064 -1;20117 -1;20236 -1;23666 -1;23728 -1;24711 -2;25086 -2;26624 -2;28190 -2;28478 -2;28709 -2;32642 -2;32774 -2;34716 -1;34750 -1;35138 -1;35169 -1;35194 -1;35225 -1;35376 -1;35437 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07101 B08256.197;17032 B08256.230;17465 B08256.199;19453 B08256.231;20064 B08256.201;20117 B08256.232;20236 B08256.203;23666 B08256.233;23728 B08256.205;24711 B08256.234;25086 B08256.207;26624 B08256.235;28190 B08256.209;28478 B08256.236;28709 B08256.211;32642 B08256.237;32774 B08256.213;24711 B08256.238;25086 B08256.215;26624 B08256.239;28190 B08256.217;28478 B08256.240;28709 B08256.219;32642 B08256.241;32774 B08256.221;34716 B08256.242;34750 B08256.223;35138 B08256.243;35169 B08256.225;35194 B08256.244;35225 B08256.227;35376 B08256.245;35437 B08256.229"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-901053) 67108864, degreeTerms% "07097 1;07100 -1;17742 -1;19422 -1;19453 -1;20064 -1;23501 -1;23547 -1;23666 -1;23728 -1;22748 -2;26569 -2;26624 -2;28190 -2;32155 -2;32265 -2;32642 -2;32774 -2;30518 -1;34871 -1;35138 -1;35169 -1;35274 -1;35325 -1;35376 -1;35437 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07100 B08256.197;17742 B08256.246;19422 B08256.200;19453 B08256.231;20064 B08256.201;23501 B08256.247;23547 B08256.204;23666 B08256.233;23728 B08256.205;22748 B08256.248;26569 B08256.208;26624 B08256.235;28190 B08256.209;32155 B08256.249;32265 B08256.212;32642 B08256.237;32774 B08256.213;22748 B08256.250;26569 B08256.216;26624 B08256.239;28190 B08256.217;32155 B08256.251;32265 B08256.220;32642 B08256.241;32774 B08256.221;30518 B08256.252;34871 B08256.224;35138 B08256.243;35169 B08256.225;35274 B08256.253;35325 B08256.228;35376 B08256.245;35437 B08256.229"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1142511) 33554432, degreeTerms% "07097 1;07099 -1;19391 -1;19904 -1;20117 -1;20236 -1;23501 -1;23547 -1;23666 -1;23728 -1;27510 -2;27635 -2;28478 -2;28709 -2;32155 -2;32265 -2;32642 -2;32774 -2;34927 -1;34969 -1;35194 -1;35225 -1;35274 -1;35325 -1;35376 -1;35437 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07099 B08256.197;19391 B08256.254;19904 B08256.202;20117 B08256.232;20236 B08256.203;23501 B08256.247;23547 B08256.204;23666 B08256.233;23728 B08256.205;27510 B08256.255;27635 B08256.210;28478 B08256.236;28709 B08256.211;32155 B08256.249;32265 B08256.212;32642 B08256.237;32774 B08256.213;27510 B08256.256;27635 B08256.218;28478 B08256.240;28709 B08256.219;32155 B08256.251;32265 B08256.220;32642 B08256.241;32774 B08256.221;34927 B08256.257;34969 B08256.226;35194 B08256.244;35225 B08256.227;35274 B08256.253;35325 B08256.228;35376 B08256.245;35437 B08256.229"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-181845) 33554432, degreeTerms% "07097 1;07098 -1;21852 -1;24516 -1;24711 -1;25086 -1;22748 -1;26569 -1;26624 -1;28190 -1;27510 -1;27635 -1;28478 -1;28709 -1;32155 -1;32265 -1;32642 -1;32774 -1;28100 -1;34685 -1;34716 -1;34750 -1;30518 -1;34871 -1;35138 -1;35169 -1;34927 -1;34969 -1;35194 -1;35225 -1;35274 -1;35325 -1;35376 -1;35437 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07098 B08256.258;21852 B08256.259;24516 B08256.206;24711 B08256.234;25086 B08256.207;22748 B08256.248;26569 B08256.208;26624 B08256.235;28190 B08256.209;27510 B08256.255;27635 B08256.210;28478 B08256.236;28709 B08256.211;32155 B08256.249;32265 B08256.212;32642 B08256.237;32774 B08256.213;28100 B08256.260;34685 B08256.222;34716 B08256.242;34750 B08256.223;30518 B08256.252;34871 B08256.224;35138 B08256.243;35169 B08256.225;34927 B08256.257;34969 B08256.226;35194 B08256.244;35225 B08256.227;35274 B08256.253;35325 B08256.228;35376 B08256.245;35437 B08256.229"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-181845) 33554432, degreeTerms% "07097 1;07098 -1;21852 -1;24516 -1;24711 -1;25086 -1;22748 -1;26569 -1;26624 -1;28190 -1;27510 -1;27635 -1;28478 -1;28709 -1;32155 -1;32265 -1;32642 -1;32774 -1;28100 -1;34685 -1;34716 -1;34750 -1;30518 -1;34871 -1;35138 -1;35169 -1;34927 -1;34969 -1;35194 -1;35225 -1;35274 -1;35325 -1;35376 -1;35437 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-366453) 67108864, degreeTerms% "01484 1;01495 -1;04140 -1;04384 -1;07305 -1;07881 -1;05713 -2;06831 -2;10072 -2;10747 -2;08495 -1;09377 -1;11315 -1;11650 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01495 B08256.159;04140 B08256.261;04384 B08256.167;05713 B08256.168;06831 B08256.169;05713 B08256.170;06831 B08256.171;08495 B08256.172;09377 B08256.173;07305 B08256.262;07881 B08256.175;10072 B08256.176;10747 B08256.177;10072 B08256.178;10747 B08256.179;11315 B08256.180;11650 B08256.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (371713) 67108864, degreeTerms% "01484 1;01491 -1;04267 -1;04384 -1;07633 -1;07881 -1;06425 -2;06831 -2;10427 -2;10747 -2;09192 -1;09377 -1;11495 -1;11650 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01491 B08256.159;04267 B08256.182;04384 B08256.167;06425 B08256.183;06831 B08256.169;06425 B08256.184;06831 B08256.171;09192 B08256.185;09377 B08256.173;07633 B08256.186;07881 B08256.175;10427 B08256.187;10747 B08256.177;10427 B08256.188;10747 B08256.179;11495 B08256.189;11650 B08256.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-346849) 67108864, degreeTerms% "01484 1;01485 -1;07106 -1;07305 -1;07633 -1;07881 -1;09815 -2;10072 -2;10427 -2;10747 -2;11090 -1;11315 -1;11495 -1;11650 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01485 B08256.159;07106 B08256.190;07305 B08256.262;07633 B08256.186;07881 B08256.175;09815 B08256.191;10072 B08256.176;10427 B08256.187;10747 B08256.177;09815 B08256.192;10072 B08256.178;10427 B08256.188;10747 B08256.179;11090 B08256.193;11315 B08256.180;11495 B08256.189;11650 B08256.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-8117) 67108864, degreeTerms% "01484 1;01487 -1;05277 -1;05713 -1;06425 -1;06831 -1;09815 -1;10072 -1;10427 -1;10747 -1;08399 -1;08495 -1;09192 -1;09377 -1;11090 -1;11315 -1;11495 -1;11650 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01487 B08256.194;05277 B08256.195;05713 B08256.168;06425 B08256.183;06831 B08256.169;08399 B08256.196;08495 B08256.172;09192 B08256.185;09377 B08256.173;09815 B08256.191;10072 B08256.176;10427 B08256.187;10747 B08256.177;11090 B08256.193;11315 B08256.180;11495 B08256.189;11650 B08256.181"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-8117) 67108864, degreeTerms% "01484 1;01487 -1;05277 -1;05713 -1;06425 -1;06831 -1;09815 -1;10072 -1;10427 -1;10747 -1;08399 -1;08495 -1;09192 -1;09377 -1;11090 -1;11315 -1;11495 -1;11650 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-32291) 8388608, degreeTerms% "07103 1;07108 -1;16792 -1;17466 -1;19407 -1;20065 -1;19905 -1;20238 -1;23548 -1;23730 -1;24518 -2;25087 -2;26545 -2;28191 -2;27638 -2;28712 -2;32267 -2;32776 -2;34687 -1;34752 -1;34872 -1;35170 -1;34970 -1;35226 -1;35326 -1;35438 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07108 B08256.197;16792 B08256.198;17466 B08256.199;19407 B08256.200;20065 B08256.201;19905 B08256.202;20238 B08256.203;23548 B08256.204;23730 B08256.205;24518 B08256.206;25087 B08256.207;26545 B08256.208;28191 B08256.209;27638 B08256.210;28712 B08256.211;32267 B08256.212;32776 B08256.213;24518 B08256.214;25087 B08256.215;26545 B08256.216;28191 B08256.217;27638 B08256.218;28712 B08256.219;32267 B08256.220;32776 B08256.221;34687 B08256.222;34752 B08256.223;34872 B08256.224;35170 B08256.225;34970 B08256.226;35226 B08256.227;35326 B08256.228;35438 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08368
end
