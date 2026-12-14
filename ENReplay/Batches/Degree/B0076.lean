module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import ENReplay.Keys.P001
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048

@[expose] public section

/- ENReplay.Batches.Degree.B0076 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-563115) 33554432, degreeTerms% "00280 1;00296 -1;00884 -1;01454 -1;02429 -1;02797 -1;01527 -1;02284 -1;02928 -1;03342 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00296 P001.0481;00884 P001.0566;01454 P001.0524;01527 P001.0525;02284 P001.0526;02429 P003.0965;02797 P001.0528;02928 P001.0529;03342 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-551193) 16777216, degreeTerms% "00280 1;00283 -1;01169 -1;02039 -1;02721 -1;03096 -1;01527 -1;02284 -1;02928 -1;03342 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00283 P001.0481;01169 P001.0535;01527 P001.0525;02039 P001.0532;02284 P001.0526;02721 P001.0536;02928 P001.0529;03096 P001.0534;03342 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-125897) 4194304, degreeTerms% "01960 1;01963 -1;05072 -1;06338 -1;07101 -1;08807 -1;08621 -1;09159 -1;11985 -1;12104 -1;09512 -1;12520 -1;09804 -1;12591 -1;12749 -1;13007 -1;13058 -1;13366 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01963 P002.0921;05072 P002.0947;06338 P002.0924;07101 P002.0939;08807 P002.0925;08621 P002.0948;09159 P002.0928;11985 P002.0941;12104 P002.0929;09512 P002.0949;12520 P002.0932;09804 P002.0943;12591 P002.0933;12749 P002.0950;13007 P002.0936;13058 P002.0945;13366 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-124545) 8388608, degreeTerms% "01960 1;01972 -1;04541 -1;06338 -1;06166 -1;08807 -1;06399 -1;09159 -1;08868 -1;12104 -1;12290 -1;12520 -1;12339 -1;12591 -1;12567 -1;13007 -1;12711 -1;13366 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01972 P002.0921;04541 P002.0922;06166 P002.0923;06338 P002.0924;08807 P002.0925;06399 P002.0926;08868 P002.0927;09159 P002.0928;12104 P002.0929;12290 P002.0955;12339 P002.0931;12520 P002.0932;12591 P002.0933;12567 P002.0934;12711 P002.0935;13007 P002.0936;13366 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1768383) 67108864, degreeTerms% "01960 1;01967 -1;04786 -1;07101 -1;06166 -1;08807 -1;07157 -1;11985 -1;08868 -1;12104 -1;07218 -1;09804 -1;12339 -1;12591 -1;09947 -1;13058 -1;12711 -1;13366 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01967 P002.0921;04786 P002.0938;06166 P002.0923;07101 P002.0939;08807 P002.0925;07157 P002.0940;08868 P002.0927;11985 P002.0941;12104 P002.0929;07218 P002.0942;12339 P002.0931;09804 P002.0943;12591 P002.0933;09947 P002.0944;12711 P002.0935;13058 P002.0945;13366 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-801663) 33554432, degreeTerms% "01960 1;01962 -1;05209 -1;08621 -1;06399 -1;09159 -1;07157 -1;11985 -1;08868 -1;12104 -1;09575 -1;12749 -1;12567 -1;13007 -1;09947 -1;13058 -1;12711 -1;13366 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01962 P002.0921;05209 P002.0956;06399 P002.0926;07157 P002.0940;08868 P002.0927;08621 P002.0948;09159 P002.0928;11985 P002.0941;12104 P002.0929;09575 P002.0952;12567 P002.0934;09947 P002.0944;12711 P002.0935;12749 P002.0950;13007 P002.0936;13058 P002.0945;13366 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4278527) 67108864, degreeTerms% "01960 1;01961 -1;06028 -1;09512 -1;12290 -1;12520 -1;07218 -1;09804 -1;12339 -1;12591 -1;09575 -1;12749 -1;12567 -1;13007 -1;09947 -1;13058 -1;12711 -1;13366 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01961 P002.0921;06028 P002.0951;12290 P002.0955;07218 P002.0942;12339 P002.0931;09512 P002.0949;12520 P002.0932;09804 P002.0943;12591 P002.0933;09575 P002.0952;12567 P002.0934;09947 P002.0944;12711 P002.0935;12749 P002.0950;13007 P002.0936;13058 P002.0945;13366 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1771389) 67108864, degreeTerms% "00279 1;00295 -1;00883 -1;01453 -1;01526 -1;02283 -1;02427 -1;02795 -1;02927 -1;03341 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00295 P001.0481;00883 P001.0523;01453 P001.0524;01526 P001.0525;02283 P001.0526;02427 P001.0527;02795 P001.0528;02927 P001.0529;03341 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13933) 16777216, degreeTerms% "00279 1;00285 -1;01114 -1;01453 -1;02038 -1;02283 -1;02559 -1;02795 -1;03095 -1;03341 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00285 P001.0481;01114 P001.0572;01453 P001.0524;02038 P001.0532;02283 P001.0526;02559 P001.0573;02795 P001.0528;03095 P001.0534;03341 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1055257) 67108864, degreeTerms% "00279 1;00282 -1;01168 -1;01526 -1;02038 -1;02283 -1;02718 -1;02927 -1;03095 -1;03341 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00282 P001.0481;01168 P001.0535;01526 P001.0525;02038 P001.0532;02283 P001.0526;02718 P001.0536;02927 P001.0529;03095 P001.0534;03341 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1761653) 67108864, degreeTerms% "00279 1;00280 -1;01960 -1;02427 -1;02559 -1;02795 -1;02718 -1;02927 -1;03095 -1;03341 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00280 P001.0481;01960 P001.0537;02427 P001.0527;02559 P001.0573;02795 P001.0528;02718 P001.0536;02927 P001.0529;03095 P001.0534;03341 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-468289) 67108864, degreeTerms% "01108 1;01115 -1;03969 -1;05494 -1;04256 -1;06406 -1;05215 -1;08339 -1;05885 -1;08910 -1;06070 -1;09615 -1;06404 -1;10218 -1;08657 -1;10623 -1;08909 -1;10873 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01115 P002.0680;03969 P002.0681;04256 P002.0653;05215 P002.0669;05885 P002.0655;06070 P002.0677;06404 P002.0657;08657 P002.0671;08909 P002.0659;05494 P002.0682;06406 P002.0661;08339 P002.0673;08910 P002.0663;09615 P002.0679;10218 P002.0665;10623 P002.0675;10873 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (46603) 8388608, degreeTerms% "01108 1;01109 -1;05071 -1;05494 -1;06072 -1;06406 -1;08229 -1;08339 -1;08658 -1;08910 -1;09510 -1;09615 -1;09614 -1;10218 -1;10355 -1;10623 -1;10622 -1;10873 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01109 P002.0680;05071 P002.0683;06072 R002.0853;05494 P002.0682;06406 P002.0661;08229 P002.0672;08658 P002.0662;08339 P002.0673;08910 P002.0663;09510 P002.0678;09614 P002.0664;09615 P002.0679;10218 P002.0665;10355 P002.0674;10622 P002.0666;10623 P002.0675;10873 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-368847) 67108864, degreeTerms% "01108 1;01116 -1;03968 -1;04256 -1;06072 -1;06406 -1;05214 -1;05885 -1;08658 -1;08910 -1;05491 -1;06404 -1;09614 -1;10218 -1;08338 -1;08909 -1;10622 -1;10873 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01116 P002.0651;03968 P005.1672;04256 P002.0653;05214 P002.0654;05885 P002.0655;05491 P002.0656;06404 P002.0657;08338 P002.0658;08909 P002.0659;06072 R002.0853;06406 P002.0661;08658 P002.0662;08910 P002.0663;09614 P002.0664;10218 P002.0665;10622 P002.0666;10873 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-270545) 33554432, degreeTerms% "01108 1;01112 -1;04905 -1;05215 -1;08229 -1;08339 -1;05214 -1;05885 -1;08658 -1;08910 -1;08228 -1;08657 -1;10355 -1;10623 -1;08338 -1;08909 -1;10622 -1;10873 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01112 P002.0680;04905 P002.0668;05214 P002.0654;05215 P002.0669;05885 P002.0655;08228 P002.0670;08338 P002.0658;08657 P002.0671;08909 P002.0659;08229 P002.0672;08658 P002.0662;08339 P002.0673;08910 P002.0663;10355 P002.0674;10622 P002.0666;10623 P002.0675;10873 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-894869) 67108864, degreeTerms% "01108 1;01110 -1;05067 -1;06070 -1;09510 -1;09615 -1;05491 -1;06404 -1;09614 -1;10218 -1;08228 -1;08657 -1;10355 -1;10623 -1;08338 -1;08909 -1;10622 -1;10873 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01110 P002.0651;05067 P002.0676;05491 P002.0656;06070 P002.0677;06404 P002.0657;08228 P002.0670;08338 P002.0658;08657 P002.0671;08909 P002.0659;09510 P002.0678;09614 P002.0664;09615 P002.0679;10218 P002.0665;10355 P002.0674;10622 P002.0666;10623 P002.0675;10873 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows04864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3343409) 67108864, degreeTerms% "05066 1;05072 -1;16282 -1;16933 -1;17032 -1;18512 -1;18127 -1;18865 -1;21958 -1;22578 -1;18216 -1;22181 -1;19053 -1;22754 -1;25668 -1;25875 -1;26027 -1;26784 -1;24159 -1;24225 -1;24711 -1;26443 -1;26527 -1;26637 -1;28108 -1;28235 -1;27419 -1;28287 -1;27726 -1;28412 -1;28512 -1;28633 -1;28754 -1;28898 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05072 R002.0854;16282 R002.0855;16933 R002.0856;17032 R002.0857;18512 R002.0858;18127 R002.0859;18865 R002.0860;21958 R002.0861;22578 R002.0862;18216 R002.0863;22181 R002.0864;19053 R002.0865;22754 R002.0866;25668 R002.0867;25875 R002.0868;26027 R002.0869;26784 R002.0870;24159 R002.0871;24225 R002.0872;24711 R002.0873;26443 R002.0874;26527 R002.0875;26637 R002.0876;28108 R002.0877;28235 R002.0878;27419 R002.0879;28287 R002.0880;27726 R002.0881;28412 R002.0882;28512 R002.0883;28633 R002.0884;28754 R002.0885;28898 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1598807) 33554432, degreeTerms% "05066 1;05071 -1;16427 -1;16933 -1;18386 -1;18512 -1;18457 -1;18865 -1;22522 -1;22578 -1;22050 -1;22181 -1;22678 -1;22754 -1;25838 -1;25875 -1;26718 -1;26784 -1;22175 -1;24225 -1;25762 -1;26443 -1;26096 -1;26637 -1;28169 -1;28235 -1;28256 -1;28287 -1;28346 -1;28412 -1;28567 -1;28633 -1;28820 -1;28898 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05071 R002.0854;16427 R002.0887;16933 R002.0856;18386 R002.0888;18512 R002.0858;18457 R002.0889;18865 R002.0860;22522 R002.0890;22578 R002.0862;22050 R002.0891;22181 R002.0864;22678 R002.0892;22754 R002.0866;25838 R002.0893;25875 R002.0868;26718 R002.0894;26784 R002.0870;22175 R002.0895;24225 R002.0872;25762 R002.0896;26443 R002.0874;26096 R002.0897;26637 R002.0876;28169 R002.0898;28235 R002.0878;28256 R002.0899;28287 R002.0880;28346 R002.0900;28412 R002.0882;28567 R002.0901;28633 R002.0884;28820 R002.0902;28898 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (677881) 33554432, degreeTerms% "05066 1;05070 -1;16694 -1;17032 -1;18386 -1;18512 -1;21822 -1;21958 -1;22522 -1;22578 -1;18938 -1;19053 -1;22678 -1;22754 -1;25982 -1;26027 -1;26718 -1;26784 -1;24480 -1;24711 -1;25762 -1;26443 -1;28074 -1;28108 -1;28169 -1;28235 -1;27465 -1;27726 -1;28346 -1;28412 -1;28688 -1;28754 -1;28820 -1;28898 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05070 R002.0854;16694 R002.0903;17032 R002.0857;18386 R002.0888;18512 R002.0858;21822 R002.0904;21958 R002.0861;22522 R002.0890;22578 R002.0862;18938 R002.0905;19053 R002.0865;22678 R002.0892;22754 R002.0866;25982 R002.0906;26027 R002.0869;26718 R002.0894;26784 R002.0870;24480 R002.0907;24711 R002.0873;25762 R002.0896;26443 R002.0874;28074 R002.0908;28108 R002.0877;28169 R002.0898;28235 R002.0878;27465 R002.0909;27726 R002.0881;28346 R002.0900;28412 R002.0882;28688 R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-186993) 67108864, degreeTerms% "05066 1;05069 -1;17929 -1;18127 -1;18457 -1;18865 -1;21822 -1;21958 -1;22522 -1;22578 -1;25620 -1;25668 -1;25838 -1;25875 -1;25982 -1;26027 -1;26718 -1;26784 -1;25978 -1;26527 -1;26096 -1;26637 -1;28074 -1;28108 -1;28169 -1;28235 -1;28457 -1;28512 -1;28567 -1;28633 -1;28688 -1;28754 -1;28820 -1;28898 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05069 R002.0854;17929 R002.0911;18127 R002.0859;18457 R002.0889;18865 R002.0860;21822 R002.0904;21958 R002.0861;22522 R002.0890;22578 R002.0862;25620 R002.0912;25668 R002.0867;25838 R002.0893;25875 R002.0868;25982 R002.0906;26027 R002.0869;26718 R002.0894;26784 R002.0870;25978 R002.0913;26527 R002.0875;26096 R002.0897;26637 R002.0876;28074 R002.0908;28108 R002.0877;28169 R002.0898;28235 R002.0878;28457 R002.0914;28512 R002.0883;28567 R002.0901;28633 R002.0884;28688 R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3038259) 67108864, degreeTerms% "05066 1;05068 -1;17991 -1;18216 -1;22050 -1;22181 -1;18938 -1;19053 -1;22678 -1;22754 -1;25620 -1;25668 -1;25838 -1;25875 -1;25982 -1;26027 -1;26718 -1;26784 -1;27398 -1;27419 -1;28256 -1;28287 -1;27465 -1;27726 -1;28346 -1;28412 -1;28457 -1;28512 -1;28567 -1;28633 -1;28688 -1;28754 -1;28820 -1;28898 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05068 R002.0854;17991 R002.0915;18216 R002.0863;22050 R002.0891;22181 R002.0864;18938 R002.0905;19053 R002.0865;22678 R002.0892;22754 R002.0866;25620 R002.0912;25668 R002.0867;25838 R002.0893;25875 R002.0868;25982 R002.0906;26027 R002.0869;26718 R002.0894;26784 R002.0870;27398 R002.0916;27419 R002.0879;28256 R002.0899;28287 R002.0880;27465 R002.0909;27726 R002.0881;28346 R002.0900;28412 R002.0882;28457 R002.0914;28512 R002.0883;28567 R002.0901;28633 R002.0884;28688 R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (159765) 4194304, degreeTerms% "05066 1;05067 -1;21797 -1;24159 -1;22175 -1;24225 -1;24480 -1;24711 -1;25762 -1;26443 -1;25978 -1;26527 -1;26096 -1;26637 -1;28074 -1;28108 -1;28169 -1;28235 -1;27398 -1;27419 -1;28256 -1;28287 -1;27465 -1;27726 -1;28346 -1;28412 -1;28457 -1;28512 -1;28567 -1;28633 -1;28688 -1;28754 -1;28820 -1;28898 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05067 R002.0854;21797 R002.0917;24159 R002.0871;22175 R002.0895;24225 R002.0872;24480 R002.0907;24711 R002.0873;25762 R002.0896;26443 R002.0874;25978 R002.0913;26527 R002.0875;26096 R002.0897;26637 R002.0876;28074 R002.0908;28108 R002.0877;28169 R002.0898;28235 R002.0878;27398 R002.0916;27419 R002.0879;28256 R002.0899;28287 R002.0880;27465 R002.0909;27726 R002.0881;28346 R002.0900;28412 R002.0882;28457 R002.0914;28512 R002.0883;28567 R002.0901;28633 R002.0884;28688 R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5580175) 67108864, degreeTerms% "00101 1;00107 -1;00320 -1;00566 -1;00563 -1;00709 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00107 P001.0443;00320 P001.0481;00563 P001.0478;00566 P001.0482;00709 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1055513) 67108864, degreeTerms% "00101 1;00102 -1;00389 -1;00566 -1;00647 -1;00709 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00102 P001.0443;00389 P001.0483;00566 P001.0482;00647 P001.0479;00709 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3247937) 33554432, degreeTerms% "00101 1;00104 -1;00376 -1;00563 -1;00647 -1;00709 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00104 P001.0443;00376 P001.0477;00563 P001.0478;00647 P001.0479;00709 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-245783) 33554432, degreeTerms% "00374 1;00380 -1;01137 -1;02604 -1;01510 -1;02894 -1;02097 -1;03204 -1;02335 -1;03450 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00380 P001.0481;01137 P001.0531;01510 P001.0524;02097 P001.0532;02335 P001.0526;02604 P001.0533;02894 P001.0528;03204 P001.0534;03450 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-234621) 4194304, degreeTerms% "00374 1;00375 -1;02009 -1;02604 -1;02470 -1;02894 -1;02742 -1;03204 -1;03004 -1;03450 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00375 P001.0481;02009 P001.0537;02470 P003.0965;02604 P001.0533;02894 P001.0528;02742 P001.0536;03004 P001.0529;03204 P001.0534;03450 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2931121) 67108864, degreeTerms% "00374 1;00390 -1;00933 -1;01510 -1;02470 -1;02894 -1;01585 -1;02335 -1;03004 -1;03450 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00390 P001.0481;00933 P001.0566;01510 P001.0524;01585 P001.0525;02335 P001.0526;02470 P003.0965;02894 P001.0528;03004 P001.0529;03450 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-958751) 67108864, degreeTerms% "00374 1;00377 -1;01209 -1;02097 -1;02742 -1;03204 -1;01585 -1;02335 -1;03004 -1;03450 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00377 P001.0481;01209 P001.0535;01585 P001.0525;02097 P001.0532;02335 P001.0526;02742 P001.0536;03004 P001.0529;03204 P001.0534;03450 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (14393) 2097152, degreeTerms% "01997 1;02000 -1;05079 -1;06345 -1;07121 -1;08835 -1;08607 -1;09152 -1;11998 -1;12128 -1;09526 -1;12534 -1;09839 -1;12626 -1;12792 -1;13020 -1;13101 -1;13379 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02000 P002.0921;05079 P002.0947;06345 P002.0924;07121 P002.0939;08835 P002.0925;08607 P002.0948;09152 P002.0928;11998 P002.0941;12128 P002.0929;09526 P003.0960;12534 P003.0963;09839 P002.0943;12626 P002.0933;12792 P002.0950;13020 P002.0936;13101 P002.0945;13379 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1316025) 67108864, degreeTerms% "01997 1;02009 -1;04552 -1;06345 -1;06186 -1;08835 -1;06378 -1;09152 -1;08882 -1;12128 -1;12307 -1;12534 -1;12357 -1;12626 -1;12574 -1;13020 -1;12718 -1;13379 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02009 P002.0921;04552 P002.0922;06186 P002.0923;06345 P002.0924;08835 P002.0925;06378 P002.0926;08882 P002.0927;09152 P002.0928;12128 P002.0929;12307 P002.0955;12357 P002.0931;12534 P003.0963;12626 P002.0933;12574 P003.0964;12718 P002.0935;13020 P002.0936;13379 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-443403) 16777216, degreeTerms% "01997 1;02004 -1;04813 -1;07121 -1;06186 -1;08835 -1;07170 -1;11998 -1;08882 -1;12128 -1;07243 -1;09839 -1;12357 -1;12626 -1;09961 -1;13101 -1;12718 -1;13379 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02004 P002.0921;04813 P002.0938;06186 P002.0923;07121 P002.0939;08835 P002.0925;07170 P002.0940;08882 P002.0927;11998 P002.0941;12128 P002.0929;07243 P002.0942;12357 P002.0931;09839 P002.0943;12626 P002.0933;09961 P002.0944;12718 P002.0935;13101 P002.0945;13379 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3379823) 67108864, degreeTerms% "01997 1;01999 -1;05139 -1;08607 -1;06378 -1;09152 -1;07170 -1;11998 -1;08882 -1;12128 -1;09582 -1;12792 -1;12574 -1;13020 -1;09961 -1;13101 -1;12718 -1;13379 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01999 P002.0921;05139 P002.0956;06378 P002.0926;07170 P002.0940;08882 P002.0927;08607 P002.0948;09152 P002.0928;11998 P002.0941;12128 P002.0929;09582 P002.0952;12574 P003.0964;09961 P002.0944;12718 P002.0935;12792 P002.0950;13020 P002.0936;13101 P002.0945;13379 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2959499) 67108864, degreeTerms% "01997 1;01998 -1;06048 -1;09526 -1;12307 -1;12534 -1;07243 -1;09839 -1;12357 -1;12626 -1;09582 -1;12792 -1;12574 -1;13020 -1;09961 -1;13101 -1;12718 -1;13379 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01998 P002.0921;06048 P002.0951;12307 P002.0955;07243 P002.0942;12357 P002.0931;09526 P003.0960;12534 P003.0963;09839 P002.0943;12626 P002.0933;09582 P002.0952;12574 P003.0964;09961 P002.0944;12718 P002.0935;12792 P002.0950;13020 P002.0936;13101 P002.0945;13379 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (3903511) 33554432, degreeTerms% "00308 1;00320 -1;00896 -1;01472 -1;01468 -1;02298 -1;02450 -1;02850 -1;02841 -1;03359 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00320 P001.0481;00896 P001.0523;01468 P001.0524;01472 P001.0525;02298 P001.0526;02450 P001.0527;02841 P001.0528;02850 P001.0570;03359 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (100311) 2097152, degreeTerms% "00308 1;00311 -1;01130 -1;01472 -1;02055 -1;02298 -1;02596 -1;02850 -1;03113 -1;03359 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00311 P001.0481;01130 P001.0535;01472 P001.0525;02055 P001.0532;02298 P001.0526;02596 P001.0536;02850 P001.0570;03113 P001.0534;03359 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (116369) 33554432, degreeTerms% "00308 1;00314 -1;01126 -1;01468 -1;02055 -1;02298 -1;02587 -1;02841 -1;03113 -1;03359 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00314 P001.0481;01126 P001.0572;01468 P001.0524;02055 P001.0532;02298 P001.0526;02587 P001.0573;02841 P001.0528;03113 P001.0534;03359 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5368535) 67108864, degreeTerms% "00308 1;00309 -1;01978 -1;02450 -1;02596 -1;02850 -1;02587 -1;02841 -1;03113 -1;03359 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00309 P001.0481;01978 P001.0537;02450 P001.0527;02587 P001.0573;02841 P001.0528;02596 P001.0536;02850 P001.0570;03113 P001.0534;03359 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-278047) 16777216, degreeTerms% "01123 1;01137 -1;03975 -1;05508 -1;04261 -1;06420 -1;05222 -1;08352 -1;05890 -1;08923 -1;06095 -1;09634 -1;06446 -1;10236 -1;08685 -1;10630 -1;08943 -1;10879 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01137 P002.0680;03975 P002.0652;04261 P002.0653;05222 P002.0654;05890 P002.0655;05508 P002.0656;06420 P002.0657;08352 P002.0658;08923 P002.0659;06095 P002.0660;06446 P002.0661;08685 P002.0662;08943 P002.0663;09634 P002.0664;10236 P002.0665;10630 P002.0666;10879 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2173483) 67108864, degreeTerms% "01123 1;01125 -1;05078 -1;05508 -1;06078 -1;06420 -1;08236 -1;08352 -1;08665 -1;08923 -1;09523 -1;09634 -1;09647 -1;10236 -1;10361 -1;10630 -1;10643 -1;10879 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01125 P002.0680;05078 P002.0676;05508 P002.0656;06078 R002.0918;06420 P002.0657;08236 P002.0670;08352 P002.0658;08665 P002.0671;08923 P002.0659;09523 P002.0678;09634 P002.0664;09647 P002.0679;10236 P002.0665;10361 P002.0674;10630 P002.0666;10643 P002.0675;10879 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-11101) 16777216, degreeTerms% "01123 1;01132 -1;03987 -1;04261 -1;06078 -1;06420 -1;05242 -1;05890 -1;08665 -1;08923 -1;05526 -1;06446 -1;09647 -1;10236 -1;08365 -1;08943 -1;10643 -1;10879 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01132 P002.0680;03987 R002.0919;04261 P002.0653;05242 P002.0669;05890 P002.0655;06078 R002.0918;06420 P002.0657;08665 P002.0671;08923 P002.0659;05526 P002.0682;06446 P002.0661;08365 P002.0673;08943 P002.0663;09647 P002.0679;10236 P002.0665;10643 P002.0675;10879 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (721677) 33554432, degreeTerms% "01123 1;01128 -1;04911 -1;05222 -1;08236 -1;08352 -1;05242 -1;05890 -1;08665 -1;08923 -1;08247 -1;08685 -1;10361 -1;10630 -1;08365 -1;08943 -1;10643 -1;10879 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01128 P002.0680;04911 P002.0668;05222 P002.0654;05242 P002.0669;05890 P002.0655;08236 P002.0670;08352 P002.0658;08665 P002.0671;08923 P002.0659;08247 P002.0672;08685 P002.0662;08365 P002.0673;08943 P002.0663;10361 P002.0674;10630 P002.0666;10643 P002.0675;10879 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1167257) 33554432, degreeTerms% "01123 1;01124 -1;05102 -1;06095 -1;09523 -1;09634 -1;05526 -1;06446 -1;09647 -1;10236 -1;08247 -1;08685 -1;10361 -1;10630 -1;08365 -1;08943 -1;10643 -1;10879 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01124 P002.0680;05102 P002.0683;06095 P002.0660;05526 P002.0682;06446 P002.0661;08247 P002.0672;08685 P002.0662;08365 P002.0673;08943 P002.0663;09523 P002.0678;09634 P002.0664;09647 P002.0679;10236 P002.0665;10361 P002.0674;10630 P002.0666;10643 P002.0675;10879 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2222215) 67108864, degreeTerms% "05073 1;05079 -1;16283 -1;16934 -1;17033 -1;18514 -1;18120 -1;18860 -1;21959 -1;22580 -1;18218 -1;22183 -1;19055 -1;22756 -1;25670 -1;25876 -1;26029 -1;26785 -1;24161 -1;24228 -1;24714 -1;26446 -1;26522 -1;26632 -1;28109 -1;28236 -1;27422 -1;28288 -1;27729 -1;28413 -1;28513 -1;28634 -1;28755 -1;28899 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05079 R002.0854;16283 R002.0855;16934 R002.0856;17033 R002.0857;18514 R002.0858;18120 R002.0859;18860 R002.0860;21959 R002.0861;22580 R002.0862;18218 R002.0863;22183 R002.0864;19055 R002.0865;22756 R002.0866;25670 R002.0867;25876 R002.0868;26029 R002.0869;26785 R002.0870;24161 R002.0871;24228 R002.0872;24714 R002.0873;26446 R002.0874;26522 R002.0875;26632 R002.0876;28109 R002.0877;28236 R002.0878;27422 R002.0879;28288 R002.0880;27729 R002.0881;28413 R002.0882;28513 R002.0883;28634 R002.0884;28755 R002.0885;28899 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-804917) 67108864, degreeTerms% "05073 1;05078 -1;16428 -1;16934 -1;18387 -1;18514 -1;18453 -1;18860 -1;22523 -1;22580 -1;22051 -1;22183 -1;22679 -1;22756 -1;25839 -1;25876 -1;26719 -1;26785 -1;22176 -1;24228 -1;25764 -1;26446 -1;26087 -1;26632 -1;28170 -1;28236 -1;28257 -1;28288 -1;28347 -1;28413 -1;28568 -1;28634 -1;28821 -1;28899 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05078 R002.0854;16428 R002.0887;16934 R002.0856;18387 R002.0888;18514 R002.0858;18453 R002.0889;18860 R002.0860;22523 R002.0890;22580 R002.0862;22051 R002.0891;22183 R002.0864;22679 R002.0892;22756 R002.0866;25839 R002.0920;25876 R002.0868;26719 R002.0894;26785 R002.0870;22176 R002.0895;24228 R002.0872;25764 R002.0896;26446 R002.0874;26087 R002.0897;26632 R002.0876;28170 R002.0898;28236 R002.0878;28257 R002.0899;28288 R002.0880;28347 R002.0900;28413 R002.0882;28568 R002.0901;28634 R002.0884;28821 R002.0902;28899 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1513557) 67108864, degreeTerms% "05073 1;05077 -1;16698 -1;17033 -1;18387 -1;18514 -1;21823 -1;21959 -1;22523 -1;22580 -1;18939 -1;19055 -1;22679 -1;22756 -1;25983 -1;26029 -1;26719 -1;26785 -1;24485 -1;24714 -1;25764 -1;26446 -1;28075 -1;28109 -1;28170 -1;28236 -1;27470 -1;27729 -1;28347 -1;28413 -1;28689 -1;28755 -1;28821 -1;28899 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05077 R002.0854;16698 R002.0903;17033 R002.0857;18387 R002.0888;18514 R002.0858;21823 R002.0904;21959 R002.0861;22523 R002.0890;22580 R002.0862;18939 R002.0905;19055 R002.0865;22679 R002.0892;22756 R002.0866;25983 R002.0906;26029 R002.0869;26719 R002.0894;26785 R002.0870;24485 R002.0907;24714 R002.0873;25764 R002.0896;26446 R002.0874;28075 R002.0908;28109 R002.0877;28170 R002.0898;28236 R002.0878;27470 R002.0909;27729 R002.0881;28347 R002.0900;28413 R002.0882;28689 R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (16745) 4194304, degreeTerms% "05073 1;05076 -1;17925 -1;18120 -1;18453 -1;18860 -1;21823 -1;21959 -1;22523 -1;22580 -1;25621 -1;25670 -1;25839 -1;25876 -1;25983 -1;26029 -1;26719 -1;26785 -1;25971 -1;26522 -1;26087 -1;26632 -1;28075 -1;28109 -1;28170 -1;28236 -1;28458 -1;28513 -1;28568 -1;28634 -1;28689 -1;28755 -1;28821 -1;28899 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05076 R002.0854;17925 R002.0911;18120 R002.0859;18453 R002.0889;18860 R002.0860;21823 R002.0904;21959 R002.0861;22523 R002.0890;22580 R002.0862;25621 R002.0912;25670 R002.0867;25839 R002.0920;25876 R002.0868;25983 R002.0906;26029 R002.0869;26719 R002.0894;26785 R002.0870;25971 R002.0913;26522 R002.0875;26087 R002.0897;26632 R002.0876;28075 R002.0908;28109 R002.0877;28170 R002.0898;28236 R002.0878;28458 R002.0914;28513 R002.0883;28568 R002.0901;28634 R002.0884;28689 R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1044447) 67108864, degreeTerms% "05073 1;05075 -1;17992 -1;18218 -1;22051 -1;22183 -1;18939 -1;19055 -1;22679 -1;22756 -1;25621 -1;25670 -1;25839 -1;25876 -1;25983 -1;26029 -1;26719 -1;26785 -1;27400 -1;27422 -1;28257 -1;28288 -1;27470 -1;27729 -1;28347 -1;28413 -1;28458 -1;28513 -1;28568 -1;28634 -1;28689 -1;28755 -1;28821 -1;28899 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05075 R002.0854;17992 R002.0915;18218 R002.0863;22051 R002.0891;22183 R002.0864;18939 R002.0905;19055 R002.0865;22679 R002.0892;22756 R002.0866;25621 R002.0912;25670 R002.0867;25839 R002.0920;25876 R002.0868;25983 R002.0906;26029 R002.0869;26719 R002.0894;26785 R002.0870;27400 R002.0916;27422 R002.0879;28257 R002.0899;28288 R002.0880;27470 R002.0909;27729 R002.0881;28347 R002.0900;28413 R002.0882;28458 R002.0914;28513 R002.0883;28568 R002.0901;28634 R002.0884;28689 R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (495631) 16777216, degreeTerms% "05073 1;05074 -1;21798 -1;24161 -1;22176 -1;24228 -1;24485 -1;24714 -1;25764 -1;26446 -1;25971 -1;26522 -1;26087 -1;26632 -1;28075 -1;28109 -1;28170 -1;28236 -1;27400 -1;27422 -1;28257 -1;28288 -1;27470 -1;27729 -1;28347 -1;28413 -1;28458 -1;28513 -1;28568 -1;28634 -1;28689 -1;28755 -1;28821 -1;28899 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05074 R002.0854;21798 R002.0917;24161 R002.0871;22176 R002.0895;24228 R002.0872;24485 R002.0907;24714 R002.0873;25764 R002.0896;26446 R002.0874;25971 R002.0913;26522 R002.0875;26087 R002.0897;26632 R002.0876;28075 R002.0908;28109 R002.0877;28170 R002.0898;28236 R002.0878;27400 R002.0916;27422 R002.0879;28257 R002.0899;28288 R002.0880;27470 R002.0909;27729 R002.0881;28347 R002.0900;28413 R002.0882;28458 R002.0914;28513 R002.0883;28568 R002.0901;28634 R002.0884;28689 R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-562823) 33554432, degreeTerms% "00338 1;00354 -1;00914 -1;01490 -1;01563 -1;02315 -1;02440 -1;02829 -1;02946 -1;03378 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00354 P001.0481;00914 P001.0523;01490 P001.0524;01563 P001.0525;02315 P001.0526;02440 P001.0577;02829 P001.0528;02946 P001.0570;03378 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2256907) 67108864, degreeTerms% "00338 1;00344 -1;01151 -1;01490 -1;02075 -1;02315 -1;02575 -1;02829 -1;03132 -1;03378 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00344 P001.0481;01151 P001.0572;01490 P001.0524;02075 P001.0532;02315 P001.0526;02575 P001.0573;02829 P001.0528;03132 P001.0534;03378 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2770503) 67108864, degreeTerms% "00338 1;00341 -1;01189 -1;01563 -1;02075 -1;02315 -1;02642 -1;02946 -1;03132 -1;03378 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00341 P001.0481;01189 P001.0535;01563 P001.0525;02075 P001.0532;02315 P001.0526;02642 P001.0536;02946 P001.0570;03132 P001.0534;03378 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2189601) 67108864, degreeTerms% "00338 1;00339 -1;01870 -1;02440 -1;02575 -1;02829 -1;02642 -1;02946 -1;03132 -1;03378 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00339 P001.0481;01870 P001.0537;02440 P001.0577;02575 P001.0573;02829 P001.0528;02642 P001.0536;02946 P001.0570;03132 P001.0534;03378 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-121889) 8388608, degreeTerms% "01144 1;01158 -1;03982 -1;05515 -1;04268 -1;06427 -1;05236 -1;08359 -1;05897 -1;08930 -1;06088 -1;09627 -1;06439 -1;10229 -1;08692 -1;10637 -1;08950 -1;10886 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01158 P002.0680;03982 P002.0652;04268 P002.0653;05236 P002.0654;05897 P002.0655;05515 P002.0656;06427 P002.0657;08359 P002.0658;08930 P002.0659;06088 P002.0660;06439 P002.0661;08692 P002.0662;08950 P002.0663;09627 P002.0664;10229 P002.0665;10637 P002.0666;10886 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-637847) 33554432, degreeTerms% "01144 1;01146 -1;05085 -1;05515 -1;06084 -1;06427 -1;08241 -1;08359 -1;08672 -1;08930 -1;09516 -1;09627 -1;09640 -1;10229 -1;10368 -1;10637 -1;10650 -1;10886 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01146 P002.0680;05085 P002.0676;05515 P002.0656;06084 R002.0918;06427 P002.0657;08241 P002.0670;08359 P002.0658;08672 P002.0671;08930 P002.0659;09516 P002.0678;09627 P002.0664;09640 P002.0679;10229 P002.0665;10368 P002.0674;10637 P002.0666;10650 P002.0675;10886 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-297465) 33554432, degreeTerms% "01144 1;01153 -1;03993 -1;04268 -1;06084 -1;06427 -1;05249 -1;05897 -1;08672 -1;08930 -1;05519 -1;06439 -1;09640 -1;10229 -1;08372 -1;08950 -1;10650 -1;10886 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01153 P002.0680;03993 R002.0919;04268 P002.0653;05249 P002.0669;05897 P002.0655;06084 R002.0918;06427 P002.0657;08672 P002.0671;08930 P002.0659;05519 P002.0682;06439 P002.0661;08372 P002.0673;08950 P002.0663;09640 P002.0679;10229 P002.0665;10650 P002.0675;10886 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-349159) 33554432, degreeTerms% "01144 1;01149 -1;04916 -1;05236 -1;08241 -1;08359 -1;05249 -1;05897 -1;08672 -1;08930 -1;08254 -1;08692 -1;10368 -1;10637 -1;08372 -1;08950 -1;10650 -1;10886 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01149 P002.0680;04916 P002.0668;05236 P002.0654;05249 P002.0669;05897 P002.0655;08241 P002.0670;08359 P002.0658;08672 P002.0671;08930 P002.0659;08254 P002.0672;08692 P002.0662;08372 P002.0673;08950 P002.0663;10368 P002.0674;10637 P002.0666;10650 P002.0675;10886 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-27895) 16777216, degreeTerms% "01144 1;01145 -1;05088 -1;06088 -1;09516 -1;09627 -1;05519 -1;06439 -1;09640 -1;10229 -1;08254 -1;08692 -1;10368 -1;10637 -1;08372 -1;08950 -1;10650 -1;10886 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01145 P002.0680;05088 P002.0683;06088 P002.0660;05519 P002.0682;06439 P002.0661;08254 P002.0672;08692 P002.0662;08372 P002.0673;08950 P002.0663;09516 P002.0678;09627 P002.0664;09640 P002.0679;10229 P002.0665;10368 P002.0674;10637 P002.0666;10650 P002.0675;10886 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5391085) 67108864, degreeTerms% "05080 1;05086 -1;16284 -1;16936 -1;17034 -1;18515 -1;18129 -1;18867 -1;21960 -1;22581 -1;18219 -1;22184 -1;19056 -1;22757 -1;25671 -1;25877 -1;26030 -1;26786 -1;24160 -1;24227 -1;24713 -1;26445 -1;26528 -1;26638 -1;28110 -1;28237 -1;27421 -1;28289 -1;27728 -1;28414 -1;28514 -1;28635 -1;28756 -1;28900 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05086 R002.0854;16284 R002.0855;16936 R002.0856;17034 R002.0857;18515 R002.0858;18129 R002.0859;18867 R002.0860;21960 R002.0861;22581 R002.0862;18219 R002.0863;22184 R002.0864;19056 R002.0865;22757 R002.0866;25671 R002.0867;25877 R002.0868;26030 R002.0869;26786 R002.0870;24160 R002.0871;24227 R002.0872;24713 R002.0873;26445 R002.0874;26528 R002.0875;26638 R002.0876;28110 R002.0877;28237 R002.0878;27421 R002.0879;28289 R002.0880;27728 R002.0881;28414 R002.0882;28514 R002.0883;28635 R002.0884;28756 R002.0885;28900 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-139315) 2097152, degreeTerms% "05080 1;05085 -1;16429 -1;16936 -1;18388 -1;18515 -1;18458 -1;18867 -1;22524 -1;22581 -1;22052 -1;22184 -1;22680 -1;22757 -1;25840 -1;25877 -1;26720 -1;26786 -1;22168 -1;24227 -1;25763 -1;26445 -1;26092 -1;26638 -1;28171 -1;28237 -1;28258 -1;28289 -1;28348 -1;28414 -1;28569 -1;28635 -1;28822 -1;28900 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05085 R002.0854;16429 R002.0887;16936 R002.0856;18388 R002.0888;18515 R002.0858;18458 R002.0889;18867 R002.0860;22524 R002.0890;22581 R002.0862;22052 R002.0891;22184 R002.0864;22680 R002.0892;22757 R002.0866;25840 R002.0893;25877 R002.0868;26720 R002.0894;26786 R002.0870;22168 R002.0895;24227 R002.0872;25763 R002.0896;26445 R002.0874;26092 R002.0897;26638 R002.0876;28171 R002.0898;28237 R002.0878;28258 R002.0899;28289 R002.0880;28348 R002.0900;28414 R002.0882;28569 R002.0901;28635 R002.0884;28822 R002.0902;28900 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1945747) 33554432, degreeTerms% "05080 1;05084 -1;16699 -1;17034 -1;18388 -1;18515 -1;21824 -1;21960 -1;22524 -1;22581 -1;18940 -1;19056 -1;22680 -1;22757 -1;25984 -1;26030 -1;26720 -1;26786 -1;24484 -1;24713 -1;25763 -1;26445 -1;28076 -1;28110 -1;28171 -1;28237 -1;27469 -1;27728 -1;28348 -1;28414 -1;28690 -1;28756 -1;28822 -1;28900 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05084 R002.0854;16699 R002.0903;17034 R002.0857;18388 R002.0888;18515 R002.0858;21824 R002.0904;21960 R002.0861;22524 R002.0890;22581 R002.0862;18940 R002.0905;19056 R002.0865;22680 R002.0892;22757 R002.0866;25984 R002.0906;26030 R002.0869;26720 R002.0894;26786 R002.0870;24484 R002.0907;24713 R002.0873;25763 R002.0896;26445 R002.0874;28076 R002.0908;28110 R002.0877;28171 R002.0898;28237 R002.0878;27469 R002.0909;27728 R002.0881;28348 R002.0900;28414 R002.0882;28690 R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-98405) 67108864, degreeTerms% "05080 1;05083 -1;17930 -1;18129 -1;18458 -1;18867 -1;21824 -1;21960 -1;22524 -1;22581 -1;25622 -1;25671 -1;25840 -1;25877 -1;25984 -1;26030 -1;26720 -1;26786 -1;25974 -1;26528 -1;26092 -1;26638 -1;28076 -1;28110 -1;28171 -1;28237 -1;28459 -1;28514 -1;28569 -1;28635 -1;28690 -1;28756 -1;28822 -1;28900 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05083 R002.0854;17930 R002.0911;18129 R002.0859;18458 R002.0889;18867 R002.0860;21824 R002.0904;21960 R002.0861;22524 R002.0890;22581 R002.0862;25622 R002.0912;25671 R002.0867;25840 R002.0893;25877 R002.0868;25984 R002.0906;26030 R002.0869;26720 R002.0894;26786 R002.0870;25974 R002.0913;26528 R002.0875;26092 R002.0897;26638 R002.0876;28076 R002.0908;28110 R002.0877;28171 R002.0898;28237 R002.0878;28459 R002.0914;28514 R002.0883;28569 R002.0901;28635 R002.0884;28690 R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (215243) 16777216, degreeTerms% "05080 1;05082 -1;17993 -1;18219 -1;22052 -1;22184 -1;18940 -1;19056 -1;22680 -1;22757 -1;25622 -1;25671 -1;25840 -1;25877 -1;25984 -1;26030 -1;26720 -1;26786 -1;27399 -1;27421 -1;28258 -1;28289 -1;27469 -1;27728 -1;28348 -1;28414 -1;28459 -1;28514 -1;28569 -1;28635 -1;28690 -1;28756 -1;28822 -1;28900 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05082 R002.0854;17993 R002.0915;18219 R002.0863;22052 R002.0891;22184 R002.0864;18940 R002.0905;19056 R002.0865;22680 R002.0892;22757 R002.0866;25622 R002.0912;25671 R002.0867;25840 R002.0893;25877 R002.0868;25984 R002.0906;26030 R002.0869;26720 R002.0894;26786 R002.0870;27399 R002.0916;27421 R002.0879;28258 R002.0899;28289 R002.0880;27469 R002.0909;27728 R002.0881;28348 R002.0900;28414 R002.0882;28459 R002.0914;28514 R002.0883;28569 R002.0901;28635 R002.0884;28690 R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (178521) 67108864, degreeTerms% "05080 1;05081 -1;21789 -1;24160 -1;22168 -1;24227 -1;24484 -1;24713 -1;25763 -1;26445 -1;25974 -1;26528 -1;26092 -1;26638 -1;28076 -1;28110 -1;28171 -1;28237 -1;27399 -1;27421 -1;28258 -1;28289 -1;27469 -1;27728 -1;28348 -1;28414 -1;28459 -1;28514 -1;28569 -1;28635 -1;28690 -1;28756 -1;28822 -1;28900 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05081 R002.0854;21789 R002.0921;24160 R002.0871;22168 R002.0895;24227 R002.0872;24484 R002.0907;24713 R002.0873;25763 R002.0896;26445 R002.0874;25974 R002.0913;26528 R002.0875;26092 R002.0897;26638 R002.0876;28076 R002.0908;28110 R002.0877;28171 R002.0898;28237 R002.0878;27399 R002.0916;27421 R002.0879;28258 R002.0899;28289 R002.0880;27469 R002.0909;27728 R002.0881;28348 R002.0900;28414 R002.0882;28459 R002.0914;28514 R002.0883;28569 R002.0901;28635 R002.0884;28690 R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04912
end
end

/- ENReplay.Batches.Degree.B0077 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-576747) 16777216, degreeTerms% "00339 1;00345 -1;01152 -1;02577 -1;01491 -1;02831 -1;02076 -1;03133 -1;02316 -1;03379 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00345 P001.0481;01152 P001.0572;01491 P001.0524;02076 P001.0532;02316 P001.0526;02577 P001.0573;02831 P001.0528;03133 P001.0534;03379 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-536755) 16777216, degreeTerms% "00339 1;00340 -1;01882 -1;02577 -1;02444 -1;02831 -1;02645 -1;03133 -1;02948 -1;03379 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00340 P001.0481;01882 P001.0537;02444 P001.0577;02577 P001.0573;02831 P001.0528;02645 P001.0536;02948 P001.0570;03133 P001.0534;03379 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-870621) 16777216, degreeTerms% "00339 1;00355 -1;00916 -1;01491 -1;02444 -1;02831 -1;01564 -1;02316 -1;02948 -1;03379 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00355 P001.0481;00916 P001.0523;01491 P001.0524;01564 P001.0525;02316 P001.0526;02444 P001.0577;02831 P001.0528;02948 P001.0570;03379 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-12058971) 67108864, degreeTerms% "00339 1;00342 -1;01190 -1;02076 -1;02645 -1;03133 -1;01564 -1;02316 -1;02948 -1;03379 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00342 P001.0481;01190 P001.0535;01564 P001.0525;02076 P001.0532;02316 P001.0526;02645 P001.0536;02948 P001.0570;03133 P001.0534;03379 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-889521) 67108864, degreeTerms% "01870 1;01873 -1;05093 -1;06233 -1;07107 -1;08681 -1;08561 -1;09116 -1;11956 -1;12045 -1;09518 -1;12526 -1;09818 -1;12605 -1;12762 -1;12975 -1;13071 -1;13334 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01873 P002.0921;05093 P002.0947;06233 P002.0924;07107 P002.0939;08681 P002.0925;08561 P002.0948;09116 P002.0928;11956 P002.0941;12045 P002.0929;09518 P002.0949;12526 P002.0932;09818 P002.0943;12605 P002.0933;12762 P002.0950;12975 P002.0936;13071 P002.0945;13334 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-989961) 33554432, degreeTerms% "01870 1;01882 -1;04506 -1;06233 -1;06091 -1;08681 -1;06252 -1;09116 -1;08693 -1;12045 -1;12296 -1;12526 -1;12346 -1;12605 -1;12550 -1;12975 -1;12679 -1;13334 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01882 P002.0921;04506 P002.0922;06091 P002.0923;06233 P002.0924;08681 P002.0925;06252 P002.0926;08693 P002.0927;09116 P002.0928;12045 P002.0929;12296 P002.0955;12346 P002.0931;12526 P002.0932;12605 P002.0933;12550 P002.0934;12679 P002.0935;12975 P002.0936;13334 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-614279) 67108864, degreeTerms% "01870 1;01877 -1;04761 -1;07107 -1;06091 -1;08681 -1;07137 -1;11956 -1;08693 -1;12045 -1;07230 -1;09818 -1;12346 -1;12605 -1;09912 -1;13071 -1;12679 -1;13334 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01877 P002.0921;04761 P002.0938;06091 P002.0923;07107 P002.0939;08681 P002.0925;07137 P002.0940;08693 P002.0927;11956 P002.0941;12045 P002.0929;07230 P002.0942;12346 P002.0931;09818 P002.0943;12605 P002.0933;09912 P002.0944;12679 P002.0935;13071 P002.0945;13334 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (679449) 67108864, degreeTerms% "01870 1;01872 -1;05188 -1;08561 -1;06252 -1;09116 -1;07137 -1;11956 -1;08693 -1;12045 -1;09542 -1;12762 -1;12550 -1;12975 -1;09912 -1;13071 -1;12679 -1;13334 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01872 P002.0921;05188 P002.0956;06252 P002.0926;07137 P002.0940;08693 P002.0927;08561 P002.0948;09116 P002.0928;11956 P002.0941;12045 P002.0929;09542 P002.0952;12550 P002.0934;09912 P002.0944;12679 P002.0935;12762 P002.0950;12975 P002.0936;13071 P002.0945;13334 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-334659) 67108864, degreeTerms% "01870 1;01871 -1;06041 -1;09518 -1;12296 -1;12526 -1;07230 -1;09818 -1;12346 -1;12605 -1;09542 -1;12762 -1;12550 -1;12975 -1;09912 -1;13071 -1;12679 -1;13334 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01871 P002.0921;06041 P002.0951;12296 P002.0955;07230 P002.0942;12346 P002.0931;09518 P002.0949;12526 P002.0932;09818 P002.0943;12605 P002.0933;09542 P002.0952;12550 P002.0934;09912 P002.0944;12679 P002.0935;12762 P002.0950;12975 P002.0936;13071 P002.0945;13334 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-9967) 4194304, degreeTerms% "01142 1;01152 -1;03994 -1;05522 -1;04267 -1;06441 -1;05250 -1;08373 -1;05896 -1;08951 -1;06082 -1;09641 -1;06425 -1;10228 -1;08671 -1;10651 -1;08929 -1;10885 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01152 P002.0680;03994 P002.0681;04267 P002.0653;05250 P002.0669;05896 P002.0655;06082 P002.0677;06425 P002.0657;08671 P002.0671;08929 P002.0659;05522 P002.0682;06441 P002.0661;08373 P002.0673;08951 P002.0663;09641 P002.0679;10228 P002.0665;10651 P002.0675;10885 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (39561) 4194304, degreeTerms% "01142 1;01143 -1;05092 -1;05522 -1;06091 -1;06441 -1;08255 -1;08373 -1;08693 -1;08951 -1;09515 -1;09641 -1;09626 -1;10228 -1;10367 -1;10651 -1;10636 -1;10885 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01143 P002.0680;05092 P002.0683;06091 P002.0660;05522 P002.0682;06441 P002.0661;08255 P002.0672;08693 P002.0662;08373 P002.0673;08951 P002.0663;09515 P002.0678;09626 P002.0664;09641 P002.0679;10228 P002.0665;10367 P002.0674;10636 P002.0666;10651 P002.0675;10885 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-98705) 16777216, degreeTerms% "01142 1;01157 -1;03981 -1;04267 -1;06091 -1;06441 -1;05235 -1;05896 -1;08693 -1;08951 -1;05512 -1;06425 -1;09626 -1;10228 -1;08358 -1;08929 -1;10636 -1;10885 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01157 P002.0680;03981 P002.0652;04267 P002.0653;05235 P002.0654;05896 P002.0655;05512 P002.0656;06425 P002.0657;08358 P002.0658;08929 P002.0659;06091 P002.0660;06441 P002.0661;08693 P002.0662;08951 P002.0663;09626 P002.0664;10228 P002.0665;10636 P002.0666;10885 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (945887) 67108864, degreeTerms% "01142 1;01148 -1;04915 -1;05250 -1;08255 -1;08373 -1;05235 -1;05896 -1;08693 -1;08951 -1;08240 -1;08671 -1;10367 -1;10651 -1;08358 -1;08929 -1;10636 -1;10885 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01148 P002.0680;04915 P002.0668;05235 P002.0654;05250 P002.0669;05896 P002.0655;08240 P002.0670;08358 P002.0658;08671 P002.0671;08929 P002.0659;08255 P002.0672;08693 P002.0662;08373 P002.0673;08951 P002.0663;10367 P002.0674;10636 P002.0666;10651 P002.0675;10885 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1103045) 33554432, degreeTerms% "01142 1;01145 -1;05081 -1;06082 -1;09515 -1;09641 -1;05512 -1;06425 -1;09626 -1;10228 -1;08240 -1;08671 -1;10367 -1;10651 -1;08358 -1;08929 -1;10636 -1;10885 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01145 P002.0680;05081 P002.0676;05512 P002.0656;06082 P002.0677;06425 P002.0657;08240 P002.0670;08358 P002.0658;08671 P002.0671;08929 P002.0659;09515 P002.0678;09626 P002.0664;09641 P002.0679;10228 P002.0665;10367 P002.0674;10636 P002.0666;10651 P002.0675;10885 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2333777) 33554432, degreeTerms% "05087 1;05093 -1;16285 -1;16937 -1;17035 -1;18516 -1;18130 -1;18868 -1;21961 -1;22582 -1;18220 -1;22185 -1;19058 -1;22759 -1;25673 -1;25881 -1;26032 -1;26791 -1;24148 -1;24215 -1;24715 -1;26431 -1;26501 -1;26611 -1;28114 -1;28238 -1;27423 -1;28293 -1;27731 -1;28415 -1;28515 -1;28636 -1;28757 -1;28901 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05093 R002.0854;16285 R002.0855;16937 R002.0856;17035 R002.0857;18516 R002.0858;18130 R002.0859;18868 R002.0860;21961 R002.0861;22582 R002.0862;18220 R002.0863;22185 R002.0864;19058 R002.0865;22759 R002.0866;25673 R002.0867;25881 R002.0868;26032 R002.0869;26791 R002.0870;24148 R002.0871;24215 R002.0872;24715 R002.0873;26431 R002.0874;26501 R002.0875;26611 R002.0876;28114 R002.0877;28238 R002.0878;27423 R002.0879;28293 R002.0880;27731 R002.0881;28415 R002.0882;28515 R002.0883;28636 R002.0884;28757 R002.0885;28901 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-53793) 1048576, degreeTerms% "05087 1;05092 -1;16417 -1;16937 -1;18389 -1;18516 -1;18435 -1;18868 -1;22525 -1;22582 -1;22053 -1;22185 -1;22681 -1;22759 -1;25844 -1;25881 -1;26725 -1;26791 -1;22150 -1;24215 -1;25741 -1;26431 -1;26074 -1;26611 -1;28172 -1;28238 -1;28262 -1;28293 -1;28349 -1;28415 -1;28570 -1;28636 -1;28823 -1;28901 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05092 R002.0854;16417 R002.0887;16937 R002.0856;18389 R002.0888;18516 R002.0858;18435 R002.0889;18868 R002.0860;22525 R002.0890;22582 R002.0862;22053 R002.0891;22185 R002.0864;22681 R002.0892;22759 R002.0866;25844 R002.0893;25881 R002.0868;26725 R002.0894;26791 R002.0870;22150 R002.0895;24215 R002.0872;25741 R002.0896;26431 R002.0874;26074 R002.0897;26611 R002.0876;28172 R002.0898;28238 R002.0878;28262 R002.0899;28293 R002.0880;28349 R002.0900;28415 R002.0882;28570 R002.0901;28636 R002.0884;28823 R002.0902;28901 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1672097) 67108864, degreeTerms% "05087 1;05091 -1;16695 -1;17035 -1;18389 -1;18516 -1;21825 -1;21961 -1;22525 -1;22582 -1;18941 -1;19058 -1;22681 -1;22759 -1;25986 -1;26032 -1;26725 -1;26791 -1;24481 -1;24715 -1;25741 -1;26431 -1;28080 -1;28114 -1;28172 -1;28238 -1;27467 -1;27731 -1;28349 -1;28415 -1;28691 -1;28757 -1;28823 -1;28901 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05091 R002.0854;16695 R002.0903;17035 R002.0857;18389 R002.0888;18516 R002.0858;21825 R002.0904;21961 R002.0861;22525 R002.0890;22582 R002.0862;18941 R002.0905;19058 R002.0865;22681 R002.0892;22759 R002.0866;25986 R002.0906;26032 R002.0869;26725 R002.0894;26791 R002.0870;24481 R002.0907;24715 R002.0873;25741 R002.0896;26431 R002.0874;28080 R002.0908;28114 R002.0877;28172 R002.0898;28238 R002.0878;27467 R002.0909;27731 R002.0881;28349 R002.0900;28415 R002.0882;28691 R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2161565) 67108864, degreeTerms% "05087 1;05090 -1;17933 -1;18130 -1;18435 -1;18868 -1;21825 -1;21961 -1;22525 -1;22582 -1;25626 -1;25673 -1;25844 -1;25881 -1;25986 -1;26032 -1;26725 -1;26791 -1;25962 -1;26501 -1;26074 -1;26611 -1;28080 -1;28114 -1;28172 -1;28238 -1;28460 -1;28515 -1;28570 -1;28636 -1;28691 -1;28757 -1;28823 -1;28901 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05090 R002.0854;17933 R002.0911;18130 R002.0859;18435 R002.0889;18868 R002.0860;21825 R002.0904;21961 R002.0861;22525 R002.0890;22582 R002.0862;25626 R002.0912;25673 R002.0867;25844 R002.0893;25881 R002.0868;25986 R002.0906;26032 R002.0869;26725 R002.0894;26791 R002.0870;25962 R002.0913;26501 R002.0875;26074 R002.0897;26611 R002.0876;28080 R002.0908;28114 R002.0877;28172 R002.0898;28238 R002.0878;28460 R002.0914;28515 R002.0883;28570 R002.0901;28636 R002.0884;28691 R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2274205) 67108864, degreeTerms% "05087 1;05089 -1;17996 -1;18220 -1;22053 -1;22185 -1;18941 -1;19058 -1;22681 -1;22759 -1;25626 -1;25673 -1;25844 -1;25881 -1;25986 -1;26032 -1;26725 -1;26791 -1;27399 -1;27423 -1;28262 -1;28293 -1;27467 -1;27731 -1;28349 -1;28415 -1;28460 -1;28515 -1;28570 -1;28636 -1;28691 -1;28757 -1;28823 -1;28901 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05089 R002.0854;17996 R002.0915;18220 R002.0863;22053 R002.0891;22185 R002.0864;18941 R002.0905;19058 R002.0865;22681 R002.0892;22759 R002.0866;25626 R002.0912;25673 R002.0867;25844 R002.0893;25881 R002.0868;25986 R002.0906;26032 R002.0869;26725 R002.0894;26791 R002.0870;27399 R002.0922;27423 R002.0879;28262 R002.0899;28293 R002.0880;27467 R002.0909;27731 R002.0881;28349 R002.0900;28415 R002.0882;28460 R002.0914;28515 R002.0883;28570 R002.0901;28636 R002.0884;28691 R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1296625) 67108864, degreeTerms% "05087 1;05088 -1;21789 -1;24148 -1;22150 -1;24215 -1;24481 -1;24715 -1;25741 -1;26431 -1;25962 -1;26501 -1;26074 -1;26611 -1;28080 -1;28114 -1;28172 -1;28238 -1;27399 -1;27423 -1;28262 -1;28293 -1;27467 -1;27731 -1;28349 -1;28415 -1;28460 -1;28515 -1;28570 -1;28636 -1;28691 -1;28757 -1;28823 -1;28901 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05088 R002.0854;21789 R002.0917;24148 R002.0871;22150 R002.0895;24215 R002.0872;24481 R002.0907;24715 R002.0873;25741 R002.0896;26431 R002.0874;25962 R002.0913;26501 R002.0875;26074 R002.0897;26611 R002.0876;28080 R002.0908;28114 R002.0877;28172 R002.0898;28238 R002.0878;27399 R002.0922;27423 R002.0879;28262 R002.0899;28293 R002.0880;27467 R002.0909;27731 R002.0881;28349 R002.0900;28415 R002.0882;28460 R002.0914;28515 R002.0883;28570 R002.0901;28636 R002.0884;28691 R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1107085) 8388608, degreeTerms% "01923 1;01926 -1;05100 -1;06310 -1;07127 -1;08772 -1;08587 -1;09140 -1;11973 -1;12075 -1;09533 -1;12544 -1;09853 -1;12644 -1;12776 -1;12994 -1;13085 -1;13353 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01926 P002.0921;05100 P002.0947;06310 P002.0924;07127 P002.0939;08772 P002.0925;08587 P002.0948;09140 P002.0928;11973 P002.0941;12075 P002.0929;09533 P003.0960;12544 P003.0963;09853 P002.0943;12644 P002.0933;12776 P002.0950;12994 P002.0936;13085 P002.0945;13353 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2696807) 33554432, degreeTerms% "01923 1;01935 -1;04529 -1;06310 -1;06147 -1;08772 -1;06329 -1;09140 -1;08784 -1;12075 -1;12311 -1;12544 -1;12370 -1;12644 -1;12583 -1;12994 -1;12729 -1;13353 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01935 P002.0921;04529 P002.0922;06147 P002.0923;06310 P002.0924;08772 P002.0925;06329 P002.0926;08784 P002.0927;09140 P002.0928;12075 P002.0929;12311 P002.0930;12370 P002.0931;12544 P003.0963;12644 P002.0933;12583 P002.0934;12729 P002.0935;12994 P002.0936;13353 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-25413) 262144, degreeTerms% "01923 1;01930 -1;04806 -1;07127 -1;06147 -1;08772 -1;07184 -1;11973 -1;08784 -1;12075 -1;07237 -1;09853 -1;12370 -1;12644 -1;09975 -1;13085 -1;12729 -1;13353 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01930 P002.0921;04806 P002.0938;06147 P002.0923;07127 P002.0939;08772 P002.0925;07184 P002.0940;08784 P002.0927;11973 P002.0941;12075 P002.0929;07237 P002.0942;12370 P002.0931;09853 P002.0943;12644 P002.0933;09975 P002.0944;12729 P002.0935;13085 P002.0945;13353 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5659371) 16777216, degreeTerms% "01923 1;01925 -1;05202 -1;08587 -1;06329 -1;09140 -1;07184 -1;11973 -1;08784 -1;12075 -1;09594 -1;12776 -1;12583 -1;12994 -1;09975 -1;13085 -1;12729 -1;13353 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01925 P002.0921;05202 P002.0956;06329 P002.0926;07184 P002.0940;08784 P002.0927;08587 P002.0948;09140 P002.0928;11973 P002.0941;12075 P002.0929;09594 P002.0952;12583 P002.0934;09975 P002.0944;12729 P002.0935;12776 P002.0950;12994 P002.0936;13085 P002.0945;13353 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-114285) 2097152, degreeTerms% "01923 1;01924 -1;05984 -1;09533 -1;12311 -1;12544 -1;07237 -1;09853 -1;12370 -1;12644 -1;09594 -1;12776 -1;12583 -1;12994 -1;09975 -1;13085 -1;12729 -1;13353 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01924 P002.0921;05984 P002.0951;12311 P002.0930;07237 P002.0942;12370 P002.0931;09533 P003.0960;12544 P003.0963;09853 P002.0943;12644 P002.0933;09594 P002.0952;12583 P002.0934;09975 P002.0944;12729 P002.0935;12776 P002.0950;12994 P002.0936;13085 P002.0945;13353 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4061483) 67108864, degreeTerms% "05094 1;05100 -1;16286 -1;16939 -1;17037 -1;18518 -1;18131 -1;18870 -1;21962 -1;22584 -1;18222 -1;22188 -1;19061 -1;22763 -1;25675 -1;25882 -1;26036 -1;26792 -1;24154 -1;24222 -1;24718 -1;26439 -1;26509 -1;26619 -1;28115 -1;28239 -1;27427 -1;28295 -1;27735 -1;28416 -1;28516 -1;28637 -1;28758 -1;28902 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05100 R002.0854;16286 R002.0855;16939 R002.0856;17037 R002.0857;18518 R002.0858;18131 R002.0859;18870 R002.0860;21962 R002.0861;22584 R002.0862;18222 R002.0863;22188 R002.0864;19061 R002.0865;22763 R002.0866;25675 R002.0867;25882 R002.0868;26036 R002.0869;26792 R002.0870;24154 R002.0871;24222 R002.0872;24718 R002.0873;26439 R002.0874;26509 R002.0875;26619 R002.0876;28115 R002.0877;28239 R002.0878;27427 R002.0879;28295 R002.0880;27735 R002.0881;28416 R002.0882;28516 R002.0883;28637 R002.0884;28758 R002.0885;28902 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3587729) 67108864, degreeTerms% "05094 1;05099 -1;16423 -1;16939 -1;18391 -1;18518 -1;18448 -1;18870 -1;22527 -1;22584 -1;22055 -1;22188 -1;22684 -1;22763 -1;25845 -1;25882 -1;26726 -1;26792 -1;22163 -1;24222 -1;25756 -1;26439 -1;26081 -1;26619 -1;28173 -1;28239 -1;28264 -1;28295 -1;28350 -1;28416 -1;28571 -1;28637 -1;28824 -1;28902 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05099 R002.0854;16423 R002.0887;16939 R002.0856;18391 R002.0888;18518 R002.0858;18448 R002.0889;18870 R002.0860;22527 R002.0890;22584 R002.0862;22055 R002.0891;22188 R002.0864;22684 R002.0892;22763 R002.0866;25845 R002.0893;25882 R002.0868;26726 R002.0894;26792 R002.0870;22163 R002.0895;24222 R002.0872;25756 R002.0896;26439 R002.0874;26081 R002.0897;26619 R002.0876;28173 R002.0898;28239 R002.0878;28264 R002.0899;28295 R002.0880;28350 R002.0900;28416 R002.0882;28571 R002.0901;28637 R002.0884;28824 R002.0902;28902 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2124767) 67108864, degreeTerms% "05094 1;05098 -1;16700 -1;17037 -1;18391 -1;18518 -1;21826 -1;21962 -1;22527 -1;22584 -1;18943 -1;19061 -1;22684 -1;22763 -1;25990 -1;26036 -1;26726 -1;26792 -1;24487 -1;24718 -1;25756 -1;26439 -1;28081 -1;28115 -1;28173 -1;28239 -1;27472 -1;27735 -1;28350 -1;28416 -1;28692 -1;28758 -1;28824 -1;28902 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05098 R002.0854;16700 R002.0903;17037 R002.0857;18391 R002.0888;18518 R002.0858;21826 R002.0904;21962 R002.0861;22527 R002.0890;22584 R002.0862;18943 R002.0905;19061 R002.0865;22684 R002.0892;22763 R002.0866;25990 R002.0906;26036 R002.0869;26726 R002.0894;26792 R002.0870;24487 R002.0907;24718 R002.0873;25756 R002.0896;26439 R002.0874;28081 R002.0908;28115 R002.0877;28173 R002.0898;28239 R002.0878;27472 R002.0909;27735 R002.0881;28350 R002.0900;28416 R002.0882;28692 R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (554207) 33554432, degreeTerms% "05094 1;05097 -1;17934 -1;18131 -1;18448 -1;18870 -1;21826 -1;21962 -1;22527 -1;22584 -1;25624 -1;25675 -1;25845 -1;25882 -1;25990 -1;26036 -1;26726 -1;26792 -1;25967 -1;26509 -1;26081 -1;26619 -1;28081 -1;28115 -1;28173 -1;28239 -1;28461 -1;28516 -1;28571 -1;28637 -1;28692 -1;28758 -1;28824 -1;28902 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05097 R002.0854;17934 R002.0911;18131 R002.0859;18448 R002.0889;18870 R002.0860;21826 R002.0904;21962 R002.0861;22527 R002.0890;22584 R002.0862;25624 R002.0912;25675 R002.0867;25845 R002.0893;25882 R002.0868;25990 R002.0906;26036 R002.0869;26726 R002.0894;26792 R002.0870;25967 R002.0913;26509 R002.0875;26081 R002.0897;26619 R002.0876;28081 R002.0908;28115 R002.0877;28173 R002.0898;28239 R002.0878;28461 R002.0914;28516 R002.0883;28571 R002.0901;28637 R002.0884;28692 R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-146529) 67108864, degreeTerms% "05094 1;05096 -1;17994 -1;18222 -1;22055 -1;22188 -1;18943 -1;19061 -1;22684 -1;22763 -1;25624 -1;25675 -1;25845 -1;25882 -1;25990 -1;26036 -1;26726 -1;26792 -1;27402 -1;27427 -1;28264 -1;28295 -1;27472 -1;27735 -1;28350 -1;28416 -1;28461 -1;28516 -1;28571 -1;28637 -1;28692 -1;28758 -1;28824 -1;28902 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05096 R002.0854;17994 R002.0915;18222 R002.0863;22055 R002.0891;22188 R002.0864;18943 R002.0905;19061 R002.0865;22684 R002.0892;22763 R002.0866;25624 R002.0912;25675 R002.0867;25845 R002.0893;25882 R002.0868;25990 R002.0906;26036 R002.0869;26726 R002.0894;26792 R002.0870;27402 R002.0922;27427 R002.0879;28264 R002.0899;28295 R002.0880;27472 R002.0909;27735 R002.0881;28350 R002.0900;28416 R002.0882;28461 R002.0914;28516 R002.0883;28571 R002.0901;28637 R002.0884;28692 R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2917905) 67108864, degreeTerms% "05094 1;05095 -1;21794 -1;24154 -1;22163 -1;24222 -1;24487 -1;24718 -1;25756 -1;26439 -1;25967 -1;26509 -1;26081 -1;26619 -1;28081 -1;28115 -1;28173 -1;28239 -1;27402 -1;27427 -1;28264 -1;28295 -1;27472 -1;27735 -1;28350 -1;28416 -1;28461 -1;28516 -1;28571 -1;28637 -1;28692 -1;28758 -1;28824 -1;28902 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05095 R002.0854;21794 R002.0917;24154 R002.0871;22163 R002.0895;24222 R002.0872;24487 R002.0907;24718 R002.0873;25756 R002.0896;26439 R002.0874;25967 R002.0913;26509 R002.0875;26081 R002.0897;26619 R002.0876;28081 R002.0908;28115 R002.0877;28173 R002.0898;28239 R002.0878;27402 R002.0922;27427 R002.0879;28264 R002.0899;28295 R002.0880;27472 R002.0909;27735 R002.0881;28350 R002.0900;28416 R002.0882;28461 R002.0914;28516 R002.0883;28571 R002.0901;28637 R002.0884;28692 R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1055513) 67108864, degreeTerms% "00101 1;00102 -1;00389 -1;00566 -1;00647 -1;00709 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00102 P001.0443;00389 P001.0483;00566 P001.0482;00647 P001.0479;00709 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5580175) 67108864, degreeTerms% "00101 1;00107 -1;00320 -1;00566 -1;00563 -1;00709 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00107 P001.0443;00320 P001.0481;00563 P001.0478;00566 P001.0482;00709 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3247937) 33554432, degreeTerms% "00101 1;00104 -1;00376 -1;00647 -1;00563 -1;00709 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00104 P001.0443;00376 P001.0477;00563 P001.0478;00647 P001.0479;00709 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-592803) 67108864, degreeTerms% "00309 1;00312 -1;01131 -1;02598 -1;01473 -1;02852 -1;02056 -1;03114 -1;02299 -1;03360 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00312 P001.0481;01131 P001.0535;01473 P001.0525;02056 P001.0532;02299 P001.0526;02598 P001.0536;02852 P001.0570;03114 P001.0534;03360 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1162841) 33554432, degreeTerms% "00309 1;00310 -1;01988 -1;02598 -1;02453 -1;02852 -1;02590 -1;03114 -1;02844 -1;03360 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00310 P001.0481;01988 P001.0537;02453 P003.0965;02590 P001.0573;02844 P001.0528;02598 P001.0536;02852 P001.0570;03114 P001.0534;03360 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (35671) 67108864, degreeTerms% "00309 1;00321 -1;00897 -1;01473 -1;02453 -1;02852 -1;01469 -1;02299 -1;02844 -1;03360 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00321 P001.0481;00897 P001.0566;01469 P001.0524;01473 P001.0525;02299 P001.0526;02453 P003.0965;02844 P001.0528;02852 P001.0570;03360 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-608321) 16777216, degreeTerms% "00309 1;00315 -1;01127 -1;02056 -1;02590 -1;03114 -1;01469 -1;02299 -1;02844 -1;03360 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00315 P001.0481;01127 P001.0572;01469 P001.0524;02056 P001.0532;02299 P001.0526;02590 P001.0573;02844 P001.0528;03114 P001.0534;03360 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (625787) 33554432, degreeTerms% "01978 1;01980 -1;05107 -1;06359 -1;07114 -1;08821 -1;08634 -1;09171 -1;11991 -1;12110 -1;09525 -1;12533 -1;09825 -1;12612 -1;12755 -1;13013 -1;13064 -1;13372 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01980 P002.0921;05107 P002.0956;06359 P002.0926;07114 P002.0940;08821 P002.0927;08634 P002.0948;09171 P002.0928;11991 P002.0941;12110 P002.0929;09525 P002.0952;12533 P002.0934;09825 P002.0944;12612 P002.0935;12755 P002.0950;13013 P002.0936;13064 P002.0945;13372 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (67847) 33554432, degreeTerms% "01978 1;01988 -1;04546 -1;06359 -1;06172 -1;08821 -1;06357 -1;09171 -1;08819 -1;12110 -1;12299 -1;12533 -1;12349 -1;12612 -1;12529 -1;13013 -1;12608 -1;13372 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01988 P002.0921;04546 P002.0922;06172 P002.0923;06357 P002.0924;08819 P002.0925;06359 P002.0926;08821 P002.0927;09171 P002.0928;12110 P002.0929;12299 P002.0955;12349 P002.0931;12529 P002.0932;12608 P002.0933;12533 P002.0934;12612 P002.0935;13013 P002.0936;13372 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1119809) 67108864, degreeTerms% "01978 1;01984 -1;04792 -1;07114 -1;06172 -1;08821 -1;07111 -1;11991 -1;08819 -1;12110 -1;07223 -1;09825 -1;12349 -1;12612 -1;09821 -1;13064 -1;12608 -1;13372 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01984 P002.0921;04792 P002.0938;06172 P002.0923;07111 P002.0939;08819 P002.0925;07114 P002.0940;08821 P002.0927;11991 P002.0941;12110 P002.0929;07223 P002.0942;12349 P002.0931;09821 P002.0943;12608 P002.0933;09825 P002.0944;12612 P002.0935;13064 P002.0945;13372 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8989699) 33554432, degreeTerms% "01978 1;01981 -1;05104 -1;08634 -1;06357 -1;09171 -1;07111 -1;11991 -1;08819 -1;12110 -1;09521 -1;12755 -1;12529 -1;13013 -1;09821 -1;13064 -1;12608 -1;13372 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01981 P002.0921;05104 P002.0947;06357 P002.0924;07111 P002.0939;08819 P002.0925;08634 P002.0948;09171 P002.0928;11991 P002.0941;12110 P002.0929;09521 P002.0949;12529 P002.0932;09821 P002.0943;12608 P002.0933;12755 P002.0950;13013 P002.0936;13064 P002.0945;13372 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-235009) 33554432, degreeTerms% "01978 1;01979 -1;06034 -1;09525 -1;12299 -1;12533 -1;07223 -1;09825 -1;12349 -1;12612 -1;09521 -1;12755 -1;12529 -1;13013 -1;09821 -1;13064 -1;12608 -1;13372 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01979 P002.0921;06034 P002.0951;12299 P002.0955;07223 P002.0942;12349 P002.0931;09521 P002.0949;12529 P002.0932;09821 P002.0943;12608 P002.0933;09525 P002.0952;12533 P002.0934;09825 P002.0944;12612 P002.0935;12755 P002.0950;13013 P002.0936;13064 P002.0945;13372 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-792597) 67108864, degreeTerms% "00373 1;00389 -1;00932 -1;01509 -1;01584 -1;02334 -1;02468 -1;02892 -1;03003 -1;03449 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00389 P001.0481;00932 P001.0523;01509 P001.0524;01584 P001.0525;02334 P001.0526;02468 P001.0527;02892 P001.0528;03003 P001.0529;03449 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-410227) 67108864, degreeTerms% "00373 1;00379 -1;01135 -1;01509 -1;02096 -1;02334 -1;02601 -1;02892 -1;03203 -1;03449 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00379 P001.0481;01135 P001.0531;01509 P001.0524;02096 P001.0532;02334 P001.0526;02601 P001.0533;02892 P001.0528;03203 P001.0534;03449 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (586423) 67108864, degreeTerms% "00373 1;00376 -1;01208 -1;01584 -1;02096 -1;02334 -1;02739 -1;03003 -1;03203 -1;03449 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00376 P001.0481;01208 P001.0535;01584 P001.0525;02096 P001.0532;02334 P001.0526;02739 P001.0536;03003 P001.0529;03203 P001.0534;03449 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-101525) 67108864, degreeTerms% "00373 1;00374 -1;01997 -1;02468 -1;02601 -1;02892 -1;02739 -1;03003 -1;03203 -1;03449 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00374 P001.0481;01997 P001.0537;02468 P001.0527;02601 P001.0533;02892 P001.0528;02739 P001.0536;03003 P001.0529;03203 P001.0534;03449 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-294157) 33554432, degreeTerms% "01121 1;01131 -1;03988 -1;05529 -1;04260 -1;06448 -1;05243 -1;08366 -1;05889 -1;08944 -1;06076 -1;09648 -1;06418 -1;10235 -1;08664 -1;10644 -1;08922 -1;10878 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01131 P002.0680;03988 P002.0681;04260 P002.0653;05243 P002.0669;05889 P002.0655;06076 P002.0677;06418 P002.0657;08664 P002.0671;08922 P002.0659;05529 P002.0682;06448 P002.0661;08366 P002.0673;08944 P002.0663;09648 P002.0679;10235 P002.0665;10644 P002.0675;10878 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-574765) 67108864, degreeTerms% "01121 1;01122 -1;05106 -1;05529 -1;06097 -1;06448 -1;08248 -1;08366 -1;08686 -1;08944 -1;09522 -1;09648 -1;09633 -1;10235 -1;10360 -1;10644 -1;10629 -1;10878 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01122 P002.0680;05106 P002.0683;06097 R002.0853;05529 P002.0682;06448 P002.0661;08248 P002.0672;08686 P002.0662;08366 P002.0673;08944 P002.0663;09522 P002.0678;09633 P002.0664;09648 P002.0679;10235 P002.0665;10360 P002.0674;10629 P002.0666;10644 P002.0675;10878 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-286727) 67108864, degreeTerms% "01121 1;01136 -1;03974 -1;04260 -1;06097 -1;06448 -1;05221 -1;05889 -1;08686 -1;08944 -1;05505 -1;06418 -1;09633 -1;10235 -1;08351 -1;08922 -1;10629 -1;10878 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01136 P002.0680;03974 P005.1672;04260 P002.0653;05221 P002.0654;05889 P002.0655;05505 P002.0656;06418 P002.0657;08351 P002.0658;08922 P002.0659;06097 R002.0853;06448 P002.0661;08686 P002.0662;08944 P002.0663;09633 P002.0664;10235 P002.0665;10629 P002.0666;10878 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (714495) 67108864, degreeTerms% "01121 1;01127 -1;04910 -1;05243 -1;08248 -1;08366 -1;05221 -1;05889 -1;08686 -1;08944 -1;08235 -1;08664 -1;10360 -1;10644 -1;08351 -1;08922 -1;10629 -1;10878 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01127 P002.0680;04910 P002.0668;05221 P002.0654;05243 P002.0669;05889 P002.0655;08235 P002.0670;08351 P002.0658;08664 P002.0671;08922 P002.0659;08248 P002.0672;08686 P002.0662;08366 P002.0673;08944 P002.0663;10360 P002.0674;10629 P002.0666;10644 P002.0675;10878 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1842127) 67108864, degreeTerms% "01121 1;01124 -1;05074 -1;06076 -1;09522 -1;09648 -1;05505 -1;06418 -1;09633 -1;10235 -1;08235 -1;08664 -1;10360 -1;10644 -1;08351 -1;08922 -1;10629 -1;10878 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01124 P002.0680;05074 P002.0676;05505 P002.0656;06076 P002.0677;06418 P002.0657;08235 P002.0670;08351 P002.0658;08664 P002.0671;08922 P002.0659;09522 P002.0678;09633 P002.0664;09648 P002.0679;10235 P002.0665;10360 P002.0674;10629 P002.0666;10644 P002.0675;10878 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3735181) 67108864, degreeTerms% "05101 1;05107 -1;16287 -1;16940 -1;17036 -1;18520 -1;18132 -1;18871 -1;21963 -1;22586 -1;18221 -1;22186 -1;19059 -1;22760 -1;25672 -1;25883 -1;26033 -1;26793 -1;24162 -1;24229 -1;24717 -1;26448 -1;26531 -1;26641 -1;28116 -1;28240 -1;27424 -1;28294 -1;27732 -1;28417 -1;28517 -1;28638 -1;28759 -1;28903 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05107 R002.0854;16287 R002.0855;16940 R002.0856;17036 R002.0857;18520 R002.0858;18132 R002.0859;18871 R002.0860;21963 R002.0861;22586 R002.0862;18221 R002.0863;22186 R002.0864;19059 R002.0865;22760 R002.0866;25672 R002.0867;25883 R002.0868;26033 R002.0869;26793 R002.0870;24162 R002.0871;24229 R002.0872;24717 R002.0873;26448 R002.0874;26531 R002.0875;26641 R002.0876;28116 R002.0877;28240 R002.0878;27424 R002.0879;28294 R002.0880;27732 R002.0881;28417 R002.0882;28517 R002.0883;28638 R002.0884;28759 R002.0885;28903 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (18941) 2097152, degreeTerms% "05101 1;05106 -1;16430 -1;16940 -1;18393 -1;18520 -1;18459 -1;18871 -1;22529 -1;22586 -1;22054 -1;22186 -1;22682 -1;22760 -1;25846 -1;25883 -1;26727 -1;26793 -1;22177 -1;24229 -1;25766 -1;26448 -1;26098 -1;26641 -1;28174 -1;28240 -1;28263 -1;28294 -1;28351 -1;28417 -1;28572 -1;28638 -1;28825 -1;28903 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05106 R002.0854;16430 R002.0887;16940 R002.0856;18393 R002.0888;18520 R002.0858;18459 R002.0889;18871 R002.0860;22529 R002.0890;22586 R002.0862;22054 R002.0891;22186 R002.0864;22682 R002.0892;22760 R002.0866;25846 R002.0893;25883 R002.0868;26727 R002.0894;26793 R002.0870;22177 R002.0895;24229 R002.0872;25766 R002.0896;26448 R002.0874;26098 R002.0897;26641 R002.0876;28174 R002.0898;28240 R002.0878;28263 R002.0899;28294 R002.0880;28351 R002.0900;28417 R002.0882;28572 R002.0901;28638 R002.0884;28825 R002.0902;28903 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (59663) 33554432, degreeTerms% "05101 1;05105 -1;16696 -1;17036 -1;18393 -1;18520 -1;21827 -1;21963 -1;22529 -1;22586 -1;18942 -1;19059 -1;22682 -1;22760 -1;25987 -1;26033 -1;26727 -1;26793 -1;24483 -1;24717 -1;25766 -1;26448 -1;28082 -1;28116 -1;28174 -1;28240 -1;27468 -1;27732 -1;28351 -1;28417 -1;28693 -1;28759 -1;28825 -1;28903 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05105 R002.0854;16696 R002.0903;17036 R002.0857;18393 R002.0888;18520 R002.0858;21827 R002.0904;21963 R002.0861;22529 R002.0890;22586 R002.0862;18942 R002.0905;19059 R002.0865;22682 R002.0892;22760 R002.0866;25987 R002.0906;26033 R002.0869;26727 R002.0894;26793 R002.0870;24483 R002.0907;24717 R002.0873;25766 R002.0896;26448 R002.0874;28082 R002.0908;28116 R002.0877;28174 R002.0898;28240 R002.0878;27468 R002.0909;27732 R002.0881;28351 R002.0900;28417 R002.0882;28693 R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (285697) 33554432, degreeTerms% "05101 1;05104 -1;17931 -1;18132 -1;18459 -1;18871 -1;21827 -1;21963 -1;22529 -1;22586 -1;25625 -1;25672 -1;25846 -1;25883 -1;25987 -1;26033 -1;26727 -1;26793 -1;25979 -1;26531 -1;26098 -1;26641 -1;28082 -1;28116 -1;28174 -1;28240 -1;28462 -1;28517 -1;28572 -1;28638 -1;28693 -1;28759 -1;28825 -1;28903 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05104 R002.0854;17931 R002.0911;18132 R002.0859;18459 R002.0889;18871 R002.0860;21827 R002.0904;21963 R002.0861;22529 R002.0890;22586 R002.0862;25625 R002.0912;25672 R002.0867;25846 R002.0893;25883 R002.0868;25987 R002.0906;26033 R002.0869;26727 R002.0894;26793 R002.0870;25979 R002.0913;26531 R002.0875;26098 R002.0897;26641 R002.0876;28082 R002.0908;28116 R002.0877;28174 R002.0898;28240 R002.0878;28462 R002.0914;28517 R002.0883;28572 R002.0901;28638 R002.0884;28693 R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-649747) 16777216, degreeTerms% "05101 1;05103 -1;17997 -1;18221 -1;22054 -1;22186 -1;18942 -1;19059 -1;22682 -1;22760 -1;25625 -1;25672 -1;25846 -1;25883 -1;25987 -1;26033 -1;26727 -1;26793 -1;27400 -1;27424 -1;28263 -1;28294 -1;27468 -1;27732 -1;28351 -1;28417 -1;28462 -1;28517 -1;28572 -1;28638 -1;28693 -1;28759 -1;28825 -1;28903 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05103 R002.0854;17997 R002.0915;18221 R002.0863;22054 R002.0891;22186 R002.0864;18942 R002.0905;19059 R002.0865;22682 R002.0892;22760 R002.0866;25625 R002.0912;25672 R002.0867;25846 R002.0893;25883 R002.0868;25987 R002.0906;26033 R002.0869;26727 R002.0894;26793 R002.0870;27400 R002.0922;27424 R002.0879;28263 R002.0899;28294 R002.0880;27468 R002.0909;27732 R002.0881;28351 R002.0900;28417 R002.0882;28462 R002.0914;28517 R002.0883;28572 R002.0901;28638 R002.0884;28693 R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2204285) 67108864, degreeTerms% "05101 1;05102 -1;21798 -1;24162 -1;22177 -1;24229 -1;24483 -1;24717 -1;25766 -1;26448 -1;25979 -1;26531 -1;26098 -1;26641 -1;28082 -1;28116 -1;28174 -1;28240 -1;27400 -1;27424 -1;28263 -1;28294 -1;27468 -1;27732 -1;28351 -1;28417 -1;28462 -1;28517 -1;28572 -1;28638 -1;28693 -1;28759 -1;28825 -1;28903 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05102 R002.0854;21798 R002.0921;24162 R002.0871;22177 R002.0895;24229 R002.0872;24483 R002.0907;24717 R002.0873;25766 R002.0896;26448 R002.0874;25979 R002.0913;26531 R002.0875;26098 R002.0897;26641 R002.0876;28082 R002.0908;28116 R002.0877;28174 R002.0898;28240 R002.0878;27400 R002.0922;27424 R002.0879;28263 R002.0899;28294 R002.0880;27468 R002.0909;27732 R002.0881;28351 R002.0900;28417 R002.0882;28462 R002.0914;28517 R002.0883;28572 R002.0901;28638 R002.0884;28693 R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-447331) 16777216, degreeTerms% "00075 1;00079 -1;00292 -1;00601 -1;00531 -1;00684 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00079 P001.0443;00292 P001.0477;00531 P001.0604;00601 P001.0479;00684 P001.0602"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1270765) 67108864, degreeTerms% "00075 1;00076 -1;00462 -1;00601 -1;00588 -1;00684 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00076 P001.0443;00462 P001.0483;00588 P001.0482;00601 P001.0479;00684 P001.0602"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2633757) 67108864, degreeTerms% "00075 1;00085 -1;00282 -1;00531 -1;00588 -1;00684 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00085 P001.0443;00282 P001.0481;00531 P001.0604;00588 P001.0482;00684 P001.0602"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2680729) 67108864, degreeTerms% "00451 1;00454 -1;01179 -1;02735 -1;01668 -1;03067 -1;02209 -1;03266 -1;02395 -1;03512 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00454 P001.0481;01179 P001.0580;01668 P001.0525;02209 P001.0532;02395 P001.0526;02735 P001.0581;03067 P001.0570;03266 P001.0534;03512 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1742777) 33554432, degreeTerms% "00451 1;00452 -1;02025 -1;02735 -1;02497 -1;03067 -1;02724 -1;03266 -1;03059 -1;03512 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00452 P001.0481;02025 P001.0537;02497 P003.0965;02724 P001.0533;03059 P001.0528;02735 P001.0581;03067 P001.0570;03266 P001.0534;03512 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-136277) 16777216, degreeTerms% "00451 1;00463 -1;00990 -1;01668 -1;02497 -1;03067 -1;01664 -1;02395 -1;03059 -1;03512 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00463 P001.0481;00990 P001.0566;01664 P001.0524;01668 P001.0525;02395 P001.0526;02497 P003.0965;03059 P001.0528;03067 P001.0570;03512 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04976
end
end
