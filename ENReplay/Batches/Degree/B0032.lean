module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (621233) 16777216, degreeTerms% "00257 1;00258 -1;01071 -1;01407 -1;01935 -1;02198 -1;02548 -1;02769 -1;02755 -1;03081 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00258 P001.0464;01071 P001.0474;01935 P001.0456;01407 P001.0466;02198 P001.0457;02548 P001.0476;02755 P001.0458;02769 P001.0463;03081 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-900401) 16777216, degreeTerms% "00257 1;00267 -1;00851 -1;01267 -1;01935 -1;02198 -1;01395 -1;02192 -1;02755 -1;03081 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00267 P001.0464;00851 P001.0452;01267 P001.0453;01395 P001.0454;02192 P001.0455;01935 P001.0456;02198 P001.0457;02755 P001.0458;03081 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (10795255) 67108864, degreeTerms% "00257 1;00260 -1;01060 -1;01928 -1;02548 -1;02769 -1;01395 -1;02192 -1;02755 -1;03081 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00260 P001.0464;01060 P001.0475;01395 P001.0454;01928 P001.0461;02192 P001.0455;02548 P001.0476;02755 P001.0458;02769 P001.0463;03081 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1869461) 67108864, degreeTerms% "01062 1;01066 -1;03941 -1;04243 -1;05156 -1;05855 -1;05465 -1;06325 -1;08290 -1;08795 -1;05985 -1;06282 -1;08568 -1;08758 -1;09599 -1;09729 -1;10021 -1;10201 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01066 P001.0608;03941 P001.0625;04243 P001.0610;05156 P001.0626;05855 P001.0612;05985 P001.0627;06282 P001.0614;08568 P001.0628;08758 P001.0616;05465 P001.0629;06325 P001.0618;08290 P001.0630;08795 P001.0620;09599 P002.0642;09729 P001.0622;10021 P001.0632;10201 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-270655) 4194304, degreeTerms% "01062 1;01071 -1;03920 -1;04243 -1;05099 -1;05855 -1;06017 -1;06325 -1;08588 -1;08795 -1;05432 -1;06282 -1;08269 -1;08758 -1;09564 -1;09729 -1;10006 -1;10201 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01071 P001.0608;03920 P001.0609;04243 P001.0610;05099 P001.0611;05855 P001.0612;05432 P001.0613;06282 P001.0614;08269 P001.0615;08758 P001.0616;06017 P001.0617;06325 P001.0618;08588 P001.0619;08795 P001.0620;09564 P001.0621;09729 P001.0622;10006 P001.0623;10201 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-357071) 8388608, degreeTerms% "01062 1;01065 -1;04724 -1;05156 -1;05099 -1;05855 -1;07068 -1;08290 -1;08588 -1;08795 -1;07026 -1;08568 -1;08269 -1;08758 -1;09775 -1;10021 -1;10006 -1;10201 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01065 P001.0608;04724 P001.0633;05099 P001.0611;05156 P001.0626;05855 P001.0612;07026 P001.0634;08269 P001.0615;08568 P001.0628;08758 P001.0616;07068 P001.0635;08588 P001.0619;08290 P001.0630;08795 P001.0620;09775 P001.0636;10006 P001.0623;10021 P001.0632;10201 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6328141) 67108864, degreeTerms% "01062 1;01063 -1;04985 -1;05465 -1;06017 -1;06325 -1;07068 -1;08290 -1;08588 -1;08795 -1;09505 -1;09599 -1;09564 -1;09729 -1;09775 -1;10021 -1;10006 -1;10201 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01063 P001.0608;04985 P001.0639;06017 P001.0617;05465 P001.0629;06325 P001.0618;07068 P001.0635;08588 P001.0619;08290 P001.0630;08795 P001.0620;09505 P001.0638;09564 P001.0621;09599 P002.0642;09729 P001.0622;09775 P001.0636;10006 P001.0623;10021 P001.0632;10201 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1992889) 16777216, degreeTerms% "01062 1;01064 -1;04952 -1;05985 -1;05432 -1;06282 -1;07026 -1;08568 -1;08269 -1;08758 -1;09505 -1;09599 -1;09564 -1;09729 -1;09775 -1;10021 -1;10006 -1;10201 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01064 P001.0608;04952 P002.0649;05432 P001.0613;05985 P001.0627;06282 P001.0614;07026 P001.0634;08269 P001.0615;08568 P001.0628;08758 P001.0616;09505 P001.0638;09564 P001.0621;09599 P002.0642;09729 P001.0622;09775 P001.0636;10006 P001.0623;10021 P001.0632;10201 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2301) 32768, degreeTerms% "00845 1;00857 -1;03826 -1;04114 -1;04046 -1;04616 -1;04804 -1;05613 -1;05327 -1;06546 -1;04824 -1;05641 -1;05355 -1;06581 -1;07185 -1;07704 -1;07555 -1;08057 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00857 P001.0452;03826 P001.0501;04046 P001.0502;04114 P001.0503;04616 P001.0504;04804 P001.0486;05327 P001.0488;05613 P001.0490;06546 P001.0492;04824 P001.0505;05355 P001.0506;05641 P001.0507;06581 P001.0508;07185 P001.0494;07555 P001.0496;07704 P001.0498;08057 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (615759) 67108864, degreeTerms% "00845 1;00848 -1;03940 -1;04114 -1;04529 -1;04616 -1;05440 -1;05613 -1;06294 -1;06546 -1;05464 -1;05641 -1;06329 -1;06581 -1;07620 -1;07704 -1;07857 -1;08057 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00848 P001.0452;03940 P001.0513;04114 P001.0503;04529 P001.0510;04616 P001.0504;05440 P001.0489;05613 P001.0490;06294 P001.0491;06546 P001.0492;05464 P001.0514;05641 P001.0507;06329 P001.0512;06581 P001.0508;07620 P001.0497;07704 P001.0498;07857 P001.0499;08057 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (7516253) 67108864, degreeTerms% "00845 1;00852 -1;03895 -1;04046 -1;04529 -1;04616 -1;05032 -1;05327 -1;06294 -1;06546 -1;05052 -1;05355 -1;06329 -1;06581 -1;07465 -1;07555 -1;07857 -1;08057 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00852 P001.0452;03895 P001.0519;04046 P001.0502;04529 P001.0510;04616 P001.0504;05032 P001.0487;05327 P001.0488;06294 P001.0491;06546 P001.0492;05052 P001.0521;05355 P001.0506;06329 P001.0512;06581 P001.0508;07465 P001.0495;07555 P001.0496;07857 P001.0499;08057 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (4710657) 67108864, degreeTerms% "00845 1;00847 -1;04723 -1;04804 -1;05440 -1;05613 -1;05032 -1;05327 -1;06294 -1;06546 -1;07067 -1;07185 -1;07620 -1;07704 -1;07465 -1;07555 -1;07857 -1;08057 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00847 P001.0452;04723 P001.0485;04804 P001.0486;05032 P001.0487;05327 P001.0488;05440 P001.0489;05613 P001.0490;06294 P001.0491;06546 P001.0492;07067 P001.0493;07185 P001.0494;07465 P001.0495;07555 P001.0496;07620 P001.0497;07704 P001.0498;07857 P001.0499;08057 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2249863) 67108864, degreeTerms% "00845 1;00846 -1;04734 -1;04824 -1;05464 -1;05641 -1;05052 -1;05355 -1;06329 -1;06581 -1;07067 -1;07185 -1;07620 -1;07704 -1;07465 -1;07555 -1;07857 -1;08057 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00846 P001.0452;04734 P001.0515;04824 P001.0505;05052 P001.0521;05355 P001.0506;05464 P001.0514;05641 P001.0507;06329 P001.0512;06581 P001.0508;07067 P001.0493;07185 P001.0494;07465 P001.0495;07555 P001.0496;07620 P001.0497;07704 P001.0498;07857 P001.0499;08057 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6438027) 67108864, degreeTerms% "03935 1;03941 -1;15970 -1;16040 -1;16295 -1;16475 -1;16342 -1;16567 -1;17689 -1;17806 -1;16726 -1;16945 -1;18136 -1;18532 -1;18236 -1;18656 -1;19075 -1;19575 -1;16735 -1;16956 -1;18141 -1;18538 -1;18241 -1;18662 -1;19081 -1;19582 -1;19383 -1;19445 -1;20028 -1;20098 -1;20132 -1;20200 -1;20270 -1;20357 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03941 P001.0609;15970 P004.1532;16040 P004.1533;16295 P004.1534;16475 P004.1535;16342 P005.1601;16567 P004.1537;17689 P004.1538;17806 P004.1539;16726 P004.1540;16945 P004.1541;18136 P004.1542;18532 P004.1543;18236 P004.1544;18656 P004.1545;19075 P004.1546;19575 P004.1547;16735 P004.1548;16956 P004.1549;18141 P004.1550;18538 P004.1551;18241 P004.1552;18662 P004.1553;19081 P004.1554;19582 P004.1555;19383 P004.1556;19445 P004.1557;20028 P004.1558;20098 P004.1559;20132 P004.1560;20200 P004.1561;20270 P004.1562;20357 P004.1563"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (398055) 8388608, degreeTerms% "03935 1;03940 -1;16018 -1;16040 -1;16423 -1;16475 -1;16518 -1;16567 -1;17775 -1;17806 -1;16900 -1;16945 -1;18442 -1;18532 -1;18617 -1;18656 -1;19520 -1;19575 -1;16906 -1;16956 -1;18448 -1;18538 -1;18623 -1;18662 -1;19527 -1;19582 -1;18970 -1;19445 -1;20059 -1;20098 -1;20161 -1;20200 -1;20309 -1;20357 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03940 P001.0609;16018 P005.1604;16040 P004.1533;16423 P004.1565;16475 P004.1535;16518 P004.1566;16567 P004.1537;17775 P004.1567;17806 P004.1539;16900 P004.1568;16945 P004.1541;18442 P004.1569;18532 P004.1543;18617 P004.1596;18656 P004.1545;19520 P004.1571;19575 P004.1547;16906 P005.1605;16956 P004.1549;18448 P004.1573;18538 P004.1551;18623 P005.1602;18662 P004.1553;19527 P004.1575;19582 P004.1555;18970 P004.1576;19445 P004.1557;20059 P004.1577;20098 P004.1559;20161 P004.1578;20200 P004.1561;20309 P004.1579;20357 P004.1563"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4899575) 67108864, degreeTerms% "03935 1;03939 -1;16221 -1;16295 -1;16423 -1;16475 -1;17659 -1;17689 -1;17775 -1;17806 -1;18064 -1;18136 -1;18442 -1;18532 -1;19030 -1;19075 -1;19520 -1;19575 -1;18069 -1;18141 -1;18448 -1;18538 -1;19036 -1;19081 -1;19527 -1;19582 -1;20008 -1;20028 -1;20059 -1;20098 -1;20231 -1;20270 -1;20309 -1;20357 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03939 P001.0609;16221 P004.1580;16295 P004.1534;16423 P004.1565;16475 P004.1535;17659 P004.1581;17689 P004.1538;17775 P004.1567;17806 P004.1539;18064 P004.1582;18136 P004.1542;18442 P004.1569;18532 P004.1543;19030 P004.1583;19075 P004.1546;19520 P004.1571;19575 P004.1547;18069 P004.1584;18141 P004.1550;18448 P004.1573;18538 P004.1551;19036 P004.1585;19081 P004.1554;19527 P004.1575;19582 P004.1555;20008 P004.1586;20028 P004.1558;20059 P004.1577;20098 P004.1559;20231 P004.1587;20270 P004.1562;20309 P004.1579;20357 P004.1563"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-396695) 8388608, degreeTerms% "03935 1;03938 -1;16253 -1;16342 -1;16518 -1;16567 -1;17659 -1;17689 -1;17775 -1;17806 -1;18204 -1;18236 -1;18617 -1;18656 -1;19030 -1;19075 -1;19520 -1;19575 -1;18209 -1;18241 -1;18623 -1;18662 -1;19036 -1;19081 -1;19527 -1;19582 -1;20114 -1;20132 -1;20161 -1;20200 -1;20231 -1;20270 -1;20309 -1;20357 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03938 P001.0609;16253 P004.1588;16342 P005.1601;16518 P004.1566;16567 P004.1537;17659 P004.1581;17689 P004.1538;17775 P004.1567;17806 P004.1539;18204 P004.1597;18236 P004.1544;18617 P004.1596;18656 P004.1545;19030 P004.1583;19075 P004.1546;19520 P004.1571;19575 P004.1547;18209 P005.1603;18241 P004.1552;18623 P005.1602;18662 P004.1553;19036 P004.1585;19081 P004.1554;19527 P004.1575;19582 P004.1555;20114 P004.1591;20132 P004.1560;20161 P004.1578;20200 P004.1561;20231 P004.1587;20270 P004.1562;20309 P004.1579;20357 P004.1563"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3337947) 67108864, degreeTerms% "03935 1;03937 -1;16676 -1;16726 -1;16900 -1;16945 -1;18064 -1;18136 -1;18442 -1;18532 -1;18204 -1;18236 -1;18617 -1;18656 -1;19030 -1;19075 -1;19520 -1;19575 -1;18922 -1;19383 -1;18970 -1;19445 -1;20008 -1;20028 -1;20059 -1;20098 -1;20114 -1;20132 -1;20161 -1;20200 -1;20231 -1;20270 -1;20309 -1;20357 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03937 P001.0609;16676 P004.1593;16726 P004.1540;16900 P004.1568;16945 P004.1541;18064 P004.1582;18136 P004.1542;18442 P004.1569;18532 P004.1543;18204 P004.1597;18236 P004.1544;18617 P004.1596;18656 P004.1545;19030 P004.1583;19075 P004.1546;19520 P004.1571;19575 P004.1547;18922 P004.1594;19383 P004.1556;18970 P004.1576;19445 P004.1557;20008 P004.1586;20028 P004.1558;20059 P004.1577;20098 P004.1559;20114 P004.1591;20132 P004.1560;20161 P004.1578;20200 P004.1561;20231 P004.1587;20270 P004.1562;20309 P004.1579;20357 P004.1563"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-178177) 16777216, degreeTerms% "03935 1;03936 -1;16685 -1;16735 -1;16906 -1;16956 -1;18069 -1;18141 -1;18448 -1;18538 -1;18209 -1;18241 -1;18623 -1;18662 -1;19036 -1;19081 -1;19527 -1;19582 -1;18922 -1;19383 -1;18970 -1;19445 -1;20008 -1;20028 -1;20059 -1;20098 -1;20114 -1;20132 -1;20161 -1;20200 -1;20231 -1;20270 -1;20309 -1;20357 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03936 P001.0609;16685 P004.1598;16735 P004.1548;16906 P005.1605;16956 P004.1549;18069 P004.1584;18141 P004.1550;18448 P004.1573;18538 P004.1551;18209 P005.1603;18241 P004.1552;18623 P005.1602;18662 P004.1553;19036 P004.1585;19081 P004.1554;19527 P004.1575;19582 P004.1555;18922 P004.1594;19383 P004.1556;18970 P004.1576;19445 P004.1557;20008 P004.1586;20028 P004.1558;20059 P004.1577;20098 P004.1559;20114 P004.1591;20132 P004.1560;20161 P004.1578;20200 P004.1561;20231 P004.1587;20270 P004.1562;20309 P004.1579;20357 P004.1563"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-9132547) 33554432, degreeTerms% "01101 1;01105 -1;03948 -1;04254 -1;05163 -1;05873 -1;05458 -1;06318 -1;08295 -1;08802 -1;06010 -1;06317 -1;08594 -1;08800 -1;09592 -1;09742 -1;10028 -1;10214 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01105 P001.0608;03948 P001.0625;04254 P001.0610;05163 P001.0626;05873 P001.0612;06010 P001.0627;06317 P001.0614;08594 P001.0628;08800 P001.0616;05458 P001.0629;06318 P001.0618;08295 P001.0630;08802 P001.0620;09592 P002.0642;09742 P001.0622;10028 P001.0632;10214 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2229809) 8388608, degreeTerms% "01101 1;01106 -1;03947 -1;04254 -1;05162 -1;05873 -1;06011 -1;06318 -1;08595 -1;08802 -1;05457 -1;06317 -1;08293 -1;08800 -1;09590 -1;09742 -1;10027 -1;10214 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01106 P002.0645;03947 P001.0609;04254 P001.0610;05162 P001.0611;05873 P001.0612;05457 P001.0613;06317 P001.0614;08293 P001.0615;08800 P001.0616;06011 P001.0617;06318 P001.0618;08595 P001.0619;08802 P001.0620;09590 P001.0621;09742 P001.0622;10027 P001.0623;10214 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-8650639) 33554432, degreeTerms% "01101 1;01104 -1;04749 -1;05163 -1;05162 -1;05873 -1;07088 -1;08295 -1;08595 -1;08802 -1;07086 -1;08594 -1;08293 -1;08800 -1;09797 -1;10028 -1;10027 -1;10214 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01104 P001.0608;04749 P001.0633;05162 P001.0611;05163 P001.0626;05873 P001.0612;07086 P001.0634;08293 P001.0615;08594 P001.0628;08800 P001.0616;07088 P001.0635;08595 P001.0619;08295 P001.0630;08802 P001.0620;09797 P001.0636;10027 P001.0623;10028 P001.0632;10214 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-15734093) 67108864, degreeTerms% "01101 1;01102 -1;04959 -1;05458 -1;06011 -1;06318 -1;07088 -1;08295 -1;08595 -1;08802 -1;09503 -1;09592 -1;09590 -1;09742 -1;09797 -1;10028 -1;10027 -1;10214 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01102 P001.0608;04959 P002.0644;06011 P001.0617;05458 P001.0629;06318 P001.0618;07088 P001.0635;08595 P001.0619;08295 P001.0630;08802 P001.0620;09503 P002.0650;09590 P001.0621;09592 P002.0642;09742 P001.0622;09797 P001.0636;10027 P001.0623;10028 P001.0632;10214 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-19541445) 67108864, degreeTerms% "01101 1;01103 -1;04957 -1;06010 -1;05457 -1;06317 -1;07086 -1;08594 -1;08293 -1;08800 -1;09503 -1;09592 -1;09590 -1;09742 -1;09797 -1;10028 -1;10027 -1;10214 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01103 P001.0608;04957 P002.0649;05457 P001.0613;06010 P001.0627;06317 P001.0614;07086 P001.0634;08293 P001.0615;08594 P001.0628;08800 P001.0616;09503 P002.0650;09590 P001.0621;09592 P002.0642;09742 P001.0622;09797 P001.0636;10027 P001.0623;10028 P001.0632;10214 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4817573) 67108864, degreeTerms% "03942 1;03948 -1;15971 -1;16041 -1;16296 -1;16476 -1;16341 -1;16566 -1;17690 -1;17807 -1;16727 -1;16946 -1;18137 -1;18533 -1;18235 -1;18655 -1;19076 -1;19576 -1;16736 -1;16957 -1;18142 -1;18539 -1;18240 -1;18661 -1;19082 -1;19583 -1;19388 -1;19450 -1;20029 -1;20099 -1;20131 -1;20201 -1;20271 -1;20358 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03948 P001.0609;15971 P004.1532;16041 P004.1533;16296 P004.1534;16476 P004.1535;16341 P005.1601;16566 P004.1537;17690 P004.1538;17807 P004.1539;16727 P004.1540;16946 P004.1541;18137 P004.1542;18533 P004.1543;18235 P004.1544;18655 P004.1545;19076 P004.1546;19576 P004.1547;16736 P004.1548;16957 P004.1549;18142 P004.1550;18539 P004.1551;18240 P004.1552;18661 P004.1553;19082 P004.1554;19583 P004.1555;19388 P004.1556;19450 P004.1557;20029 P004.1558;20099 P004.1559;20131 P004.1560;20201 P004.1561;20271 P004.1562;20358 P004.1563"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4538825) 33554432, degreeTerms% "03942 1;03947 -1;16021 -1;16041 -1;16425 -1;16476 -1;16517 -1;16566 -1;17776 -1;17807 -1;16901 -1;16946 -1;18443 -1;18533 -1;18616 -1;18655 -1;19521 -1;19576 -1;16909 -1;16957 -1;18449 -1;18539 -1;18622 -1;18661 -1;19528 -1;19583 -1;18974 -1;19450 -1;20060 -1;20099 -1;20162 -1;20201 -1;20310 -1;20358 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03947 P001.0609;16021 P004.1564;16041 P004.1533;16425 P004.1565;16476 P004.1535;16517 P004.1566;16566 P004.1537;17776 P004.1567;17807 P004.1539;16901 P004.1568;16946 P004.1541;18443 P004.1569;18533 P004.1543;18616 P004.1596;18655 P004.1545;19521 P004.1571;19576 P004.1547;16909 P004.1572;16957 P004.1549;18449 P004.1573;18539 P004.1551;18622 P005.1602;18661 P004.1553;19528 P004.1575;19583 P004.1555;18974 P004.1576;19450 P004.1557;20060 P004.1577;20099 P004.1559;20162 P004.1578;20201 P004.1561;20310 P004.1579;20358 P004.1563"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1350383) 67108864, degreeTerms% "03942 1;03946 -1;16223 -1;16296 -1;16425 -1;16476 -1;17660 -1;17690 -1;17776 -1;17807 -1;18065 -1;18137 -1;18443 -1;18533 -1;19031 -1;19076 -1;19521 -1;19576 -1;18070 -1;18142 -1;18449 -1;18539 -1;19037 -1;19082 -1;19528 -1;19583 -1;20009 -1;20029 -1;20060 -1;20099 -1;20232 -1;20271 -1;20310 -1;20358 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03946 P001.0609;16223 P004.1580;16296 P004.1534;16425 P004.1565;16476 P004.1535;17660 P004.1581;17690 P004.1538;17776 P004.1567;17807 P004.1539;18065 P004.1582;18137 P004.1542;18443 P004.1569;18533 P004.1543;19031 P004.1583;19076 P004.1546;19521 P004.1571;19576 P004.1547;18070 P004.1584;18142 P004.1550;18449 P004.1573;18539 P004.1551;19037 P004.1585;19082 P004.1554;19528 P004.1575;19583 P004.1555;20009 P004.1586;20029 P004.1558;20060 P004.1577;20099 P004.1559;20232 P004.1587;20271 P004.1562;20310 P004.1579;20358 P004.1563"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2898595) 67108864, degreeTerms% "03942 1;03945 -1;16251 -1;16341 -1;16517 -1;16566 -1;17660 -1;17690 -1;17776 -1;17807 -1;18203 -1;18235 -1;18616 -1;18655 -1;19031 -1;19076 -1;19521 -1;19576 -1;18208 -1;18240 -1;18622 -1;18661 -1;19037 -1;19082 -1;19528 -1;19583 -1;20113 -1;20131 -1;20162 -1;20201 -1;20232 -1;20271 -1;20310 -1;20358 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03945 P001.0609;16251 P004.1588;16341 P005.1601;16517 P004.1566;16566 P004.1537;17660 P004.1581;17690 P004.1538;17776 P004.1567;17807 P004.1539;18203 P004.1597;18235 P004.1544;18616 P004.1596;18655 P004.1545;19031 P004.1583;19076 P004.1546;19521 P004.1571;19576 P004.1547;18208 P005.1603;18240 P004.1552;18622 P005.1602;18661 P004.1553;19037 P004.1585;19082 P004.1554;19528 P004.1575;19583 P004.1555;20113 P004.1591;20131 P004.1560;20162 P004.1578;20201 P004.1561;20232 P004.1587;20271 P004.1562;20310 P004.1579;20358 P004.1563"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-11837871) 67108864, degreeTerms% "03942 1;03944 -1;16677 -1;16727 -1;16901 -1;16946 -1;18065 -1;18137 -1;18443 -1;18533 -1;18203 -1;18235 -1;18616 -1;18655 -1;19031 -1;19076 -1;19521 -1;19576 -1;18926 -1;19388 -1;18974 -1;19450 -1;20009 -1;20029 -1;20060 -1;20099 -1;20113 -1;20131 -1;20162 -1;20201 -1;20232 -1;20271 -1;20310 -1;20358 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03944 P001.0609;16677 P004.1593;16727 P004.1540;16901 P004.1568;16946 P004.1541;18065 P004.1582;18137 P004.1542;18443 P004.1569;18533 P004.1543;18203 P004.1597;18235 P004.1544;18616 P004.1596;18655 P004.1545;19031 P004.1583;19076 P004.1546;19521 P004.1571;19576 P004.1547;18926 P004.1594;19388 P004.1556;18974 P004.1576;19450 P004.1557;20009 P004.1586;20029 P004.1558;20060 P004.1577;20099 P004.1559;20113 P004.1591;20131 P004.1560;20162 P004.1578;20201 P004.1561;20232 P004.1587;20271 P004.1562;20310 P004.1579;20358 P004.1563"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (9458395) 67108864, degreeTerms% "03942 1;03943 -1;16686 -1;16736 -1;16909 -1;16957 -1;18070 -1;18142 -1;18449 -1;18539 -1;18208 -1;18240 -1;18622 -1;18661 -1;19037 -1;19082 -1;19528 -1;19583 -1;18926 -1;19388 -1;18974 -1;19450 -1;20009 -1;20029 -1;20060 -1;20099 -1;20113 -1;20131 -1;20162 -1;20201 -1;20232 -1;20271 -1;20310 -1;20358 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03943 P001.0609;16686 P004.1598;16736 P004.1548;16909 P004.1572;16957 P004.1549;18070 P004.1584;18142 P004.1550;18449 P004.1573;18539 P004.1551;18208 P005.1603;18240 P004.1552;18622 P005.1602;18661 P004.1553;19037 P004.1585;19082 P004.1554;19528 P004.1575;19583 P004.1555;18926 P004.1594;19388 P004.1556;18974 P004.1576;19450 P004.1557;20009 P004.1586;20029 P004.1558;20060 P004.1577;20099 P004.1559;20113 P004.1591;20131 P004.1560;20162 P004.1578;20201 P004.1561;20232 P004.1587;20271 P004.1562;20310 P004.1579;20358 P004.1563"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;00007 -1;00031 -1;00084 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00007 P001.0441;00031 P001.0442;00084 P001.0443"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;00007 -1;00031 -1;00084 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00019 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-481889) 16777216, degreeTerms% "00019 1;00020 -1;00232 -1;00476 -1;00406 -1;00581 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00020 P001.0442;00232 P001.0450;00406 P001.0472;00476 P001.0446;00581 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1846933) 67108864, degreeTerms% "00019 1;00023 -1;00169 -1;00476 -1;00281 -1;00581 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00023 P001.0442;00169 P001.0444;00281 P001.0445;00476 P001.0446;00581 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00019 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2224939) 33554432, degreeTerms% "00019 1;00033 -1;00121 -1;00406 -1;00281 -1;00581 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00033 P001.0442;00121 P001.0471;00281 P001.0445;00406 P001.0472;00581 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1650895) 16777216, degreeTerms% "00017 1;00031 -1;00119 -1;00279 -1;00399 -1;00579 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00031 P001.0442;00119 P001.0448;00279 P001.0445;00399 P001.0449;00579 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1477135) 67108864, degreeTerms% "00017 1;00021 -1;00167 -1;00279 -1;00474 -1;00579 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00021 P001.0442;00167 P001.0444;00279 P001.0445;00474 P001.0446;00579 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2215083) 33554432, degreeTerms% "00017 1;00018 -1;00216 -1;00399 -1;00474 -1;00579 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00018 P001.0442;00216 P001.0450;00399 P001.0449;00474 P001.0446;00579 P001.0447"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1674313) 67108864, degreeTerms% "00163 1;00164 -1;01011 -1;01286 -1;01837 -1;02033 -1;02515 -1;02629 -1;02622 -1;03023 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00164 P001.0464;01011 P001.0468;01837 P001.0607;01286 P001.0466;02033 P001.0457;02515 P001.0462;02622 P001.0458;02629 P001.0463;03023 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-222649) 16777216, degreeTerms% "00163 1;00169 -1;00755 -1;01286 -1;01109 -1;02033 -1;01834 -1;02629 -1;02030 -1;03023 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00169 P001.0464;00755 P001.0465;01109 P001.0453;01834 P001.0461;02030 P001.0455;01286 P001.0466;02033 P001.0457;02629 P001.0463;03023 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (547983) 67108864, degreeTerms% "00163 1;00172 -1;00751 -1;01837 -1;01109 -1;02033 -1;01274 -1;02622 -1;02030 -1;03023 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00172 P001.0451;00751 P001.0484;01109 P001.0453;01274 P001.0454;02030 P001.0455;01837 P001.0607;02033 P001.0457;02622 P001.0458;03023 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1772723) 67108864, degreeTerms% "00163 1;00166 -1;00999 -1;02515 -1;01834 -1;02629 -1;01274 -1;02622 -1;02030 -1;03023 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00166 P001.0464;00999 P001.0460;01274 P001.0454;01834 P001.0461;02030 P001.0455;02515 P001.0462;02622 P001.0458;02629 P001.0463;03023 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2070579) 67108864, degreeTerms% "00226 1;00232 -1;00873 -1;01428 -1;01249 -1;02256 -1;01909 -1;02781 -1;02156 -1;03062 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00232 P001.0464;00873 P001.0465;01249 P001.0453;01909 P001.0461;02156 P001.0516;01428 P001.0466;02256 P001.0457;02781 P001.0517;03062 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1406213) 67108864, degreeTerms% "00226 1;00227 -1;01016 -1;01428 -1;01972 -1;02256 -1;02517 -1;02781 -1;02721 -1;03062 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00227 P001.0464;01016 P001.0474;01972 P001.0456;01428 P001.0466;02256 P001.0457;02517 P001.0467;02721 P001.0458;02781 P001.0517;03062 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1263469) 33554432, degreeTerms% "00226 1;00242 -1;00814 -1;01249 -1;01972 -1;02256 -1;01376 -1;02156 -1;02721 -1;03062 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00242 P001.0464;00814 P001.0452;01249 P001.0453;01376 P001.0518;02156 P001.0516;01972 P001.0456;02256 P001.0457;02721 P001.0458;03062 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (825487) 67108864, degreeTerms% "00226 1;00229 -1;01080 -1;01909 -1;02517 -1;02781 -1;01376 -1;02156 -1;02721 -1;03062 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00229 P001.0464;01080 P001.0460;01376 P001.0518;01909 P001.0461;02156 P001.0516;02517 P001.0467;02721 P001.0458;02781 P001.0517;03062 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3185795) 67108864, degreeTerms% "01007 1;01011 -1;03954 -1;04214 -1;05177 -1;05826 -1;05484 -1;06388 -1;08319 -1;08893 -1;05972 -1;06261 -1;08542 -1;08716 -1;09605 -1;09710 -1;10035 -1;10182 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01011 P001.0608;03954 P001.0625;04214 P001.0610;05177 P001.0626;05826 P001.0612;05972 P001.0627;06261 P001.0614;08542 P005.1606;08716 P001.0616;05484 P001.0629;06388 P001.0618;08319 P001.0630;08893 P001.0620;09605 P001.0631;09710 P001.0622;10035 P001.0632;10182 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1369789) 67108864, degreeTerms% "01007 1;01016 -1;03901 -1;04214 -1;05071 -1;05826 -1;06056 -1;06388 -1;08622 -1;08893 -1;05413 -1;06261 -1;08229 -1;08716 -1;09538 -1;09710 -1;09985 -1;10182 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01016 P001.0608;03901 P001.0609;04214 P001.0610;05071 P001.0611;05826 P001.0612;05413 P001.0613;06261 P001.0614;08229 P001.0615;08716 P001.0616;06056 P001.0617;06388 P001.0618;08622 P001.0619;08893 P001.0620;09538 P001.0621;09710 P001.0622;09985 P001.0623;10182 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-18521) 8388608, degreeTerms% "01007 1;01010 -1;04698 -1;05177 -1;05071 -1;05826 -1;07041 -1;08319 -1;08622 -1;08893 -1;07012 -1;08542 -1;08229 -1;08716 -1;09759 -1;10035 -1;09985 -1;10182 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01010 P001.0608;04698 P001.0633;05071 P001.0611;05177 P001.0626;05826 P001.0612;07012 P005.1607;08229 P001.0615;08542 P005.1606;08716 P001.0616;07041 P001.0635;08622 P001.0619;08319 P001.0630;08893 P001.0620;09759 P001.0636;09985 P001.0623;10035 P001.0632;10182 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (551031) 33554432, degreeTerms% "01007 1;01008 -1;04989 -1;05484 -1;06056 -1;06388 -1;07041 -1;08319 -1;08622 -1;08893 -1;09493 -1;09605 -1;09538 -1;09710 -1;09759 -1;10035 -1;09985 -1;10182 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01008 P001.0608;04989 P002.0644;06056 P001.0617;05484 P001.0629;06388 P001.0618;07041 P001.0635;08622 P001.0619;08319 P001.0630;08893 P001.0620;09493 P001.0638;09538 P001.0621;09605 P001.0631;09710 P001.0622;09759 P001.0636;09985 P001.0623;10035 P001.0632;10182 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1210797) 33554432, degreeTerms% "01007 1;01009 -1;04940 -1;05972 -1;05413 -1;06261 -1;07012 -1;08542 -1;08229 -1;08716 -1;09493 -1;09605 -1;09538 -1;09710 -1;09759 -1;10035 -1;09985 -1;10182 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01009 P001.0608;04940 P001.0637;05413 P001.0613;05972 P001.0627;06261 P001.0614;07012 P005.1607;08229 P001.0615;08542 P005.1606;08716 P001.0616;09493 P001.0638;09538 P001.0621;09605 P001.0631;09710 P001.0622;09759 P001.0636;09985 P001.0623;10035 P001.0632;10182 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-696439) 8388608, degreeTerms% "00864 1;00873 -1;03831 -1;04120 -1;04064 -1;04633 -1;04836 -2;05683 -2;05390 -2;06651 -2;07211 -1;07709 -1;07561 -1;08063 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00873 P001.0452;03831 P001.0501;04064 P001.0502;04120 P001.0503;04633 P001.0504;04836 P001.0486;05390 P001.0488;05683 P001.0490;06651 P001.0492;04836 P001.0505;05390 P001.0506;05683 P001.0507;06651 P001.0508;07211 P001.0494;07561 P001.0496;07709 P004.1379;08063 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (612991) 67108864, degreeTerms% "00864 1;00866 -1;03953 -1;04120 -1;04541 -1;04633 -1;05483 -2;05683 -2;06399 -2;06651 -2;07625 -1;07709 -1;07863 -1;08063 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00866 P001.0452;03953 P001.0513;04120 P001.0503;04541 P001.0510;04633 P001.0504;05483 P001.0489;05683 P001.0490;06399 P001.0491;06651 P001.0492;05483 P001.0514;05683 P001.0507;06399 P001.0512;06651 P001.0508;07625 P004.1381;07709 P004.1379;07863 P001.0499;08063 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-51765) 2097152, degreeTerms% "00864 1;00869 -1;03884 -1;04064 -1;04541 -1;04633 -1;05045 -2;05390 -2;06399 -2;06651 -2;07471 -1;07561 -1;07863 -1;08063 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00869 P001.0452;03884 P001.0519;04064 P001.0502;04541 P001.0510;04633 P001.0504;05045 P001.0520;05390 P001.0488;06399 P001.0491;06651 P001.0492;05045 P001.0521;05390 P001.0506;06399 P001.0512;06651 P001.0508;07471 P001.0495;07561 P001.0496;07863 P001.0499;08063 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1183645) 33554432, degreeTerms% "00864 1;00865 -1;04741 -1;04836 -1;05483 -1;05683 -1;05045 -1;05390 -1;06399 -1;06651 -1;07093 -1;07211 -1;07625 -1;07709 -1;07471 -1;07561 -1;07863 -1;08063 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00865 P001.0484;04741 P001.0522;04836 P001.0486;05045 P001.0520;05390 P001.0488;05483 P001.0489;05683 P001.0490;06399 P001.0491;06651 P001.0492;07093 P001.0493;07211 P001.0494;07471 P001.0495;07561 P001.0496;07625 P004.1381;07709 P004.1379;07863 P001.0499;08063 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1183645) 33554432, degreeTerms% "00864 1;00865 -1;04741 -1;04836 -1;05483 -1;05683 -1;05045 -1;05390 -1;06399 -1;06651 -1;07093 -1;07211 -1;07625 -1;07709 -1;07471 -1;07561 -1;07863 -1;08063 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3514059) 33554432, degreeTerms% "03949 1;03954 -1;15972 -1;16042 -1;16298 -1;16478 -1;16345 -1;16576 -1;17694 -1;17820 -1;16738 -2;16963 -2;18145 -2;18547 -2;18251 -2;18677 -2;19095 -2;19602 -2;19380 -1;19442 -1;20030 -1;20100 -1;20133 -1;20202 -1;20272 -1;20359 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03954 P001.0609;15972 P004.1532;16042 P004.1533;16298 P004.1534;16478 P004.1535;16345 P005.1601;16576 P004.1537;17694 P004.1538;17820 P004.1539;16738 P004.1540;16963 P004.1541;18145 P004.1542;18547 P004.1543;18251 P004.1544;18677 P004.1545;19095 P004.1546;19602 P004.1547;16738 P004.1548;16963 P004.1549;18145 P004.1550;18547 P004.1551;18251 P004.1552;18677 P004.1553;19095 P004.1554;19602 P004.1555;19380 P004.1556;19442 P004.1557;20030 P004.1558;20100 P004.1559;20133 P005.1608;20202 P004.1561;20272 P004.1562;20359 P004.1563"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1404405) 33554432, degreeTerms% "03949 1;03953 -1;16015 -1;16042 -1;16427 -1;16478 -1;16524 -1;16576 -1;17780 -1;17820 -1;16903 -2;16963 -2;18457 -2;18547 -2;18631 -2;18677 -2;19547 -2;19602 -2;18968 -1;19442 -1;20061 -1;20100 -1;20163 -1;20202 -1;20311 -1;20359 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03953 P001.0609;16015 P005.1604;16042 P004.1533;16427 P004.1565;16478 P004.1535;16524 P004.1566;16576 P004.1537;17780 P004.1567;17820 P004.1539;16903 P005.1609;16963 P004.1541;18457 P004.1569;18547 P004.1543;18631 P004.1596;18677 P004.1545;19547 P004.1571;19602 P004.1547;16903 P005.1605;16963 P004.1549;18457 P004.1573;18547 P004.1551;18631 P005.1602;18677 P004.1553;19547 P004.1575;19602 P004.1555;18968 P004.1576;19442 P004.1557;20061 P004.1577;20100 P004.1559;20163 P004.1578;20202 P004.1561;20311 P004.1579;20359 P004.1563"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (4517469) 67108864, degreeTerms% "03949 1;03952 -1;16224 -1;16298 -1;16427 -1;16478 -1;17661 -1;17694 -1;17780 -1;17820 -1;18073 -2;18145 -2;18457 -2;18547 -2;19050 -2;19095 -2;19547 -2;19602 -2;20010 -1;20030 -1;20061 -1;20100 -1;20233 -1;20272 -1;20311 -1;20359 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03952 P001.0609;16224 P004.1580;16298 P004.1534;16427 P004.1565;16478 P004.1535;17661 P004.1581;17694 P004.1538;17780 P004.1567;17820 P004.1539;18073 P004.1582;18145 P004.1542;18457 P004.1569;18547 P004.1543;19050 P004.1583;19095 P004.1546;19547 P004.1571;19602 P004.1547;18073 P004.1584;18145 P004.1550;18457 P004.1573;18547 P004.1551;19050 P004.1585;19095 P004.1554;19547 P004.1575;19602 P004.1555;20010 P004.1586;20030 P004.1558;20061 P004.1577;20100 P004.1559;20233 P004.1587;20272 P004.1562;20311 P004.1579;20359 P004.1563"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-473701) 33554432, degreeTerms% "03949 1;03951 -1;16259 -1;16345 -1;16524 -1;16576 -1;17661 -1;17694 -1;17780 -1;17820 -1;18214 -2;18251 -2;18631 -2;18677 -2;19050 -2;19095 -2;19547 -2;19602 -2;20115 -1;20133 -1;20163 -1;20202 -1;20233 -1;20272 -1;20311 -1;20359 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03951 P001.0609;16259 P004.1588;16345 P005.1601;16524 P004.1566;16576 P004.1537;17661 P004.1581;17694 P004.1538;17780 P004.1567;17820 P004.1539;18214 P004.1597;18251 P004.1544;18631 P004.1596;18677 P004.1545;19050 P004.1583;19095 P004.1546;19547 P004.1571;19602 P004.1547;18214 P005.1603;18251 P004.1552;18631 P005.1602;18677 P004.1553;19050 P004.1585;19095 P004.1554;19547 P004.1575;19602 P004.1555;20115 P005.1610;20133 P005.1608;20163 P004.1578;20202 P004.1561;20233 P004.1587;20272 P004.1562;20311 P004.1579;20359 P004.1563"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-308265) 33554432, degreeTerms% "03949 1;03950 -1;16688 -1;16738 -1;16903 -1;16963 -1;18073 -1;18145 -1;18457 -1;18547 -1;18214 -1;18251 -1;18631 -1;18677 -1;19050 -1;19095 -1;19547 -1;19602 -1;18920 -1;19380 -1;18968 -1;19442 -1;20010 -1;20030 -1;20061 -1;20100 -1;20115 -1;20133 -1;20163 -1;20202 -1;20233 -1;20272 -1;20311 -1;20359 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03950 P004.1592;16688 P004.1593;16738 P004.1540;16903 P005.1609;16963 P004.1541;18073 P004.1582;18145 P004.1542;18457 P004.1569;18547 P004.1543;18214 P004.1597;18251 P004.1544;18631 P004.1596;18677 P004.1545;19050 P004.1583;19095 P004.1546;19547 P004.1571;19602 P004.1547;18920 P004.1594;19380 P004.1556;18968 P004.1576;19442 P004.1557;20010 P004.1586;20030 P004.1558;20061 P004.1577;20100 P004.1559;20115 P005.1610;20133 P005.1608;20163 P004.1578;20202 P004.1561;20233 P004.1587;20272 P004.1562;20311 P004.1579;20359 P004.1563"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-308265) 33554432, degreeTerms% "03949 1;03950 -1;16688 -1;16738 -1;16903 -1;16963 -1;18073 -1;18145 -1;18457 -1;18547 -1;18214 -1;18251 -1;18631 -1;18677 -1;19050 -1;19095 -1;19547 -1;19602 -1;18920 -1;19380 -1;18968 -1;19442 -1;20010 -1;20030 -1;20061 -1;20100 -1;20115 -1;20133 -1;20163 -1;20202 -1;20233 -1;20272 -1;20311 -1;20359 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-13642501) 67108864, degreeTerms% "00048 1;00057 -1;00141 -1;00338 -1;00329 -1;00611 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00057 P001.0442;00141 P001.0448;00329 P001.0445;00338 P001.0449;00611 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7297) 262144, degreeTerms% "00048 1;00049 -1;00190 -1;00338 -1;00490 -1;00611 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00049 P001.0442;00190 P001.0450;00338 P001.0449;00490 P001.0446;00611 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02096
end
