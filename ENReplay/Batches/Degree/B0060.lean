module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.R001
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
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
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-327871) 16777216, degreeTerms% "04694 1;04700 -1;16176 -1;16694 -1;16701 -1;17942 -1;16773 -1;18083 -1;21643 -1;21858 -1;16778 -1;21649 -1;18098 -1;21875 -1;18282 -1;22235 -1;22243 -1;24243 -1;21752 -1;21822 -1;21843 -1;22483 -1;24488 -1;24654 -1;24741 -1;24841 -1;24495 -1;24746 -1;24662 -1;24846 -1;24873 -1;24971 -1;24976 -1;25046 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04700 R001.0381;16176 R001.0382;16694 R001.0383;16701 R001.0384;17942 R001.0385;16773 R001.0386;18083 R001.0387;21643 R001.0388;21858 R001.0389;16778 R001.0390;21649 R001.0391;18098 R001.0392;21875 R001.0393;18282 R001.0394;22235 R001.0395;22243 R001.0396;24243 R001.0397;21752 R001.0398;21822 R001.0399;21843 R001.0400;22483 R001.0401;24488 R001.0402;24654 R001.0403;24741 R001.0404;24841 R001.0405;24495 R001.0406;24746 R001.0407;24662 R001.0408;24846 R001.0409;24873 R001.0410;24971 R001.0411;24976 R001.0412;25046 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4487759) 67108864, degreeTerms% "04694 1;04699 -1;16214 -1;16694 -1;16859 -1;17942 -1;17975 -1;18083 -1;21801 -1;21858 -1;21627 -1;21649 -1;21806 -1;21875 -1;22145 -1;22235 -1;24212 -1;24243 -1;18055 -1;21822 -1;18829 -1;22483 -1;24627 -1;24654 -1;24786 -1;24841 -1;24701 -1;24746 -1;24791 -1;24846 -1;24916 -1;24971 -1;25008 -1;25046 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04699 R001.0381;16214 R001.0414;16694 R001.0383;16859 R001.0415;17942 R001.0385;17975 R001.0416;18083 R001.0387;21801 R001.0417;21858 R001.0389;21627 R001.0418;21649 R001.0391;21806 R001.0419;21875 R001.0393;22145 R001.0420;22235 R001.0395;24212 R001.0421;24243 R001.0397;18055 R001.0422;21822 R001.0399;18829 R001.0423;22483 R001.0401;24627 R001.0424;24654 R001.0403;24786 R001.0425;24841 R001.0405;24701 R001.0426;24746 R001.0407;24791 R001.0427;24846 R001.0409;24916 R001.0428;24971 R001.0411;25008 R001.0429;25046 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6392157) 67108864, degreeTerms% "04694 1;04698 -1;16224 -1;16701 -1;16859 -1;17942 -1;21621 -1;21643 -1;21801 -1;21858 -1;17979 -1;18098 -1;21806 -1;21875 -1;22153 -1;22243 -1;24212 -1;24243 -1;18073 -1;21843 -1;18829 -1;22483 -1;24696 -1;24741 -1;24786 -1;24841 -1;24635 -1;24662 -1;24791 -1;24846 -1;24921 -1;24976 -1;25008 -1;25046 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04698 R001.0381;16224 R001.0430;16701 R001.0384;16859 R001.0415;17942 R001.0385;21621 R001.0431;21643 R001.0388;21801 R001.0417;21858 R001.0389;17979 R001.0432;18098 R001.0392;21806 R001.0419;21875 R001.0393;22153 R001.0433;22243 R001.0396;24212 R001.0421;24243 R001.0397;18073 R001.0434;21843 R001.0400;18829 R001.0423;22483 R001.0401;24696 R001.0435;24741 R001.0404;24786 R001.0425;24841 R001.0405;24635 R001.0436;24662 R001.0408;24791 R001.0427;24846 R001.0409;24921 R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (5298855) 67108864, degreeTerms% "04694 1;04697 -1;16673 -1;16773 -1;17975 -1;18083 -1;21621 -1;21643 -1;21801 -1;21858 -1;18200 -1;18282 -1;22145 -1;22235 -1;22153 -1;22243 -1;24212 -1;24243 -1;24462 -1;24488 -1;24627 -1;24654 -1;24696 -1;24741 -1;24786 -1;24841 -1;24856 -1;24873 -1;24916 -1;24971 -1;24921 -1;24976 -1;25008 -1;25046 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04697 R001.0381;16673 R001.0438;16773 R001.0386;17975 R001.0416;18083 R001.0387;21621 R001.0431;21643 R001.0388;21801 R001.0417;21858 R001.0389;18200 R001.0439;18282 R001.0394;22145 R001.0420;22235 R001.0395;22153 R001.0433;22243 R001.0396;24212 R001.0421;24243 R001.0397;24462 R001.0440;24488 R001.0402;24627 R001.0424;24654 R001.0403;24696 R001.0435;24741 R001.0404;24786 R001.0425;24841 R001.0405;24856 R001.0441;24873 R001.0410;24916 R001.0428;24971 R001.0411;24921 R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (824613) 16777216, degreeTerms% "04694 1;04696 -1;16679 -1;16778 -1;21627 -1;21649 -1;17979 -1;18098 -1;21806 -1;21875 -1;18200 -1;18282 -1;22145 -1;22235 -1;22153 -1;22243 -1;24212 -1;24243 -1;24467 -1;24495 -1;24701 -1;24746 -1;24635 -1;24662 -1;24791 -1;24846 -1;24856 -1;24873 -1;24916 -1;24971 -1;24921 -1;24976 -1;25008 -1;25046 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04696 R001.0381;16679 R001.0442;16778 R001.0390;21627 R001.0418;21649 R001.0391;17979 R001.0432;18098 R001.0392;21806 R001.0419;21875 R001.0393;18200 R001.0439;18282 R001.0394;22145 R001.0420;22235 R001.0395;22153 R001.0433;22243 R001.0396;24212 R001.0421;24243 R001.0397;24467 R001.0443;24495 R001.0406;24701 R001.0426;24746 R001.0407;24635 R001.0436;24662 R001.0408;24791 R001.0427;24846 R001.0409;24856 R001.0441;24873 R001.0410;24916 R001.0428;24971 R001.0411;24921 R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (3861737) 67108864, degreeTerms% "04694 1;04695 -1;17918 -1;21752 -1;18055 -1;21822 -1;18073 -1;21843 -1;18829 -1;22483 -1;24462 -1;24488 -1;24627 -1;24654 -1;24696 -1;24741 -1;24786 -1;24841 -1;24467 -1;24495 -1;24701 -1;24746 -1;24635 -1;24662 -1;24791 -1;24846 -1;24856 -1;24873 -1;24916 -1;24971 -1;24921 -1;24976 -1;25008 -1;25046 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04695 R001.0381;17918 R001.0444;21752 R001.0398;18055 R001.0422;21822 R001.0399;18073 R001.0434;21843 R001.0400;18829 R001.0423;22483 R001.0401;24462 R001.0440;24488 R001.0402;24627 R001.0424;24654 R001.0403;24696 R001.0435;24741 R001.0404;24786 R001.0425;24841 R001.0405;24467 R001.0443;24495 R001.0406;24701 R001.0426;24746 R001.0407;24635 R001.0436;24662 R001.0408;24791 R001.0427;24846 R001.0409;24856 R001.0441;24873 R001.0410;24916 R001.0428;24971 R001.0411;24921 R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00060 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6789727) 33554432, degreeTerms% "00060 1;00065 -1;00156 -1;00355 -2;00626 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00065 P001.0442;00156 P001.0448;00355 P001.0445;00355 P001.0449;00626 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00060 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1006247) 33554432, degreeTerms% "00060 1;00061 -1;00207 -1;00355 -1;00505 -1;00626 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00061 P001.0599;00207 P001.0444;00355 P001.0445;00505 P001.0446;00626 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1006247) 33554432, degreeTerms% "00060 1;00061 -1;00207 -1;00355 -1;00505 -1;00626 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (5458243) 67108864, degreeTerms% "00201 1;00211 -1;00782 -1;01877 -1;01157 -1;02119 -1;01325 -1;02657 -1;02081 -1;03045 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00211 P001.0464;00782 P001.0452;01157 P001.0453;01325 P001.0454;02081 P001.0455;01877 P001.0456;02119 P001.0457;02657 P001.0458;03045 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2567589) 33554432, degreeTerms% "00201 1;00202 -1;01049 -1;01877 -1;01343 -1;02119 -1;02536 -1;02657 -1;02704 -1;03045 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00202 P001.0464;01049 P001.0468;01877 P001.0456;01343 P001.0466;02119 P001.0457;02536 P001.0462;02657 P001.0458;02704 P001.0463;03045 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-981601) 67108864, degreeTerms% "00201 1;00207 -1;00795 -1;01157 -1;01343 -1;02119 -1;01860 -1;02081 -1;02704 -1;03045 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00207 P001.0464;00795 P001.0465;01157 P001.0453;01860 P001.0461;02081 P001.0455;01343 P001.0466;02119 P001.0457;02704 P001.0463;03045 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2899137) 16777216, degreeTerms% "00201 1;00204 -1;01034 -1;01325 -1;02536 -1;02657 -1;01860 -1;02081 -1;02704 -1;03045 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00204 P001.0464;01034 P001.0460;01325 P001.0454;01860 P001.0461;02081 P001.0455;02536 P001.0462;02657 P001.0458;02704 P001.0463;03045 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5041547) 67108864, degreeTerms% "01043 1;01045 -1;04705 -1;05091 -2;05844 -1;07023 -2;08258 -2;08559 -2;08750 -2;09769 -1;09998 -2;10194 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01045 P002.0645;04705 P001.0633;05091 P001.0611;05091 P001.0626;05844 P001.0612;07023 P001.0634;08258 P001.0615;08559 P001.0628;08750 P001.0616;07023 P001.0635;08559 P001.0619;08258 P001.0630;08750 P001.0620;09769 P001.0636;09998 P001.0623;09998 P001.0632;10194 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (843445) 67108864, degreeTerms% "01043 1;01049 -1;03913 -1;05091 -1;04232 -1;05844 -1;05445 -1;08258 -1;06286 -2;08750 -2;05989 -1;08559 -1;09569 -1;09998 -1;09722 -1;10194 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01049 P002.0645;03913 P001.0609;04232 P001.0610;05091 P001.0611;05844 P001.0612;05445 P001.0613;06286 P001.0614;08258 P001.0615;08750 P001.0616;05989 P001.0617;06286 P001.0618;08559 P001.0619;08750 P001.0620;09569 P001.0621;09722 P001.0622;09998 P001.0623;10194 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (843445) 67108864, degreeTerms% "01043 1;01049 -1;03913 -1;05091 -1;04232 -1;05844 -1;05989 -1;08559 -1;06286 -2;08750 -2;05445 -1;08258 -1;09569 -1;09998 -1;09722 -1;10194 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01049 P002.0645;03913 P001.0609;04232 P001.0610;05091 P001.0611;05844 P001.0612;05445 P001.0613;06286 P001.0614;08258 P001.0615;08750 P001.0616;05989 P001.0617;06286 P001.0618;08559 P001.0619;08750 P001.0620;09569 P001.0621;09722 P001.0622;09998 P001.0623;10194 P001.0624"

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

end EN.Certificate.ReplayDegreeRows.Rows03840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1600109) 33554432, degreeTerms% "01043 1;01044 -1;04964 -1;07023 -1;05445 -1;08258 -1;05989 -1;08559 -1;06286 -1;08750 -1;09500 -1;09769 -1;09569 -2;09998 -2;09722 -1;10194 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01044 P002.0645;04964 P001.0637;05445 P001.0613;05989 P001.0627;06286 P001.0614;07023 P001.0634;08258 P001.0615;08559 P001.0628;08750 P001.0616;09500 P001.0638;09569 P001.0621;09569 P002.0642;09722 P001.0622;09769 P001.0636;09998 P001.0623;09998 P001.0632;10194 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1600109) 33554432, degreeTerms% "01043 1;01044 -1;04964 -1;07023 -1;05989 -1;08559 -1;05445 -1;08258 -1;06286 -1;08750 -1;09500 -1;09769 -1;09569 -2;09998 -2;09722 -1;10194 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01044 P002.0645;04964 P001.0637;05445 P001.0613;05989 P001.0627;06286 P001.0614;07023 P001.0634;08258 P001.0615;08559 P001.0628;08750 P001.0616;09500 P001.0638;09569 P001.0621;09569 P002.0642;09722 P001.0622;09769 P001.0636;09998 P001.0623;09998 P001.0632;10194 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00147 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-86151) 33554432, degreeTerms% "00147 1;00156 -1;00744 -1;00916 -2;01547 -1;00960 -1;01564 -2;01797 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00156 P001.0448;00744 P003.1205;00916 P001.0585;00916 P001.0586;01547 P001.0587;00960 P003.1206;01564 P001.0589;01564 P001.0590;01797 P001.0591"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00147 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6096243) 67108864, degreeTerms% "00147 1;00149 -1;00777 -1;00916 -1;01299 -1;01547 -1;01316 -1;01564 -1;01716 -1;01797 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00149 P001.0600;00777 P001.0596;00916 P001.0585;01299 P001.0597;01547 P001.0587;01316 P001.0593;01564 P001.0589;01716 P001.0595;01797 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (6096243) 67108864, degreeTerms% "00147 1;00149 -1;00777 -1;00916 -1;01299 -1;01547 -1;01316 -1;01564 -1;01716 -1;01797 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00147 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5872849) 67108864, degreeTerms% "00147 1;00148 -1;00826 -1;00960 -1;01316 -2;01564 -2;01716 -1;01797 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00148 P001.0448;00826 P001.0592;00960 P003.1206;01316 P001.0593;01564 P001.0589;01316 P001.0594;01564 P001.0590;01716 P001.0595;01797 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-348161) 67108864, degreeTerms% "00768 1;00782 -1;03802 -1;04761 -1;03981 -1;05230 -1;04081 -1;05548 -1;04573 -1;06468 -1;04765 -1;07137 -1;05235 -1;07505 -1;05554 -1;07656 -1;06474 -1;08030 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00782 P001.0452;03802 P001.0501;03981 P001.0502;04081 P001.0503;04573 P001.0504;04761 P001.0486;05230 P001.0488;05548 P001.0490;06468 P001.0492;04765 P001.0505;05235 P001.0506;05554 P001.0507;06474 P001.0508;07137 P001.0494;07505 P001.0496;07656 P001.0498;08030 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-815241) 67108864, degreeTerms% "00768 1;00770 -1;04704 -1;04761 -1;04997 -1;05230 -1;05418 -1;05548 -1;06216 -1;06468 -1;07019 -1;07137 -1;07415 -1;07505 -1;07572 -1;07656 -1;07830 -1;08030 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00770 P001.0452;04704 P001.0522;04761 P001.0486;04997 P001.0487;05230 P001.0488;05418 P004.1302;05548 P001.0490;06216 P001.0491;06468 P001.0492;07019 P001.0493;07137 P001.0494;07415 P001.0495;07505 P001.0496;07572 P001.0497;07656 P001.0498;07830 P001.0499;08030 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1771595) 67108864, degreeTerms% "00768 1;00777 -1;03878 -1;03981 -1;04997 -1;05230 -1;04499 -1;04573 -1;06216 -1;06468 -1;05002 -1;05235 -1;07415 -1;07505 -1;06222 -1;06474 -1;07830 -1;08030 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00777 P001.0452;03878 P001.0509;03981 P001.0502;04499 P001.0510;04573 P001.0504;04997 P001.0487;05230 P001.0488;06216 P001.0491;06468 P001.0492;05002 P001.0511;05235 P001.0506;06222 P001.0512;06474 P001.0508;07415 P001.0495;07505 P001.0496;07830 P001.0499;08030 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (151265) 33554432, degreeTerms% "00768 1;00773 -1;03905 -1;04081 -1;05418 -1;05548 -1;04499 -1;04573 -1;06216 -1;06468 -1;05422 -1;05554 -1;07572 -1;07656 -1;06222 -1;06474 -1;07830 -1;08030 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00773 P001.0452;03905 P001.0513;04081 P001.0503;04499 P001.0510;04573 P001.0504;05418 P004.1302;05548 P001.0490;06216 P001.0491;06468 P001.0492;05422 P004.1303;05554 P001.0507;06222 P001.0512;06474 P001.0508;07572 P001.0497;07656 P001.0498;07830 P001.0499;08030 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-492677) 8388608, degreeTerms% "00768 1;00769 -1;04707 -1;04765 -1;07019 -1;07137 -1;05002 -1;05235 -1;07415 -1;07505 -1;05422 -1;05554 -1;07572 -1;07656 -1;06222 -1;06474 -1;07830 -1;08030 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00769 P001.0452;04707 P001.0515;04765 P001.0505;05002 P001.0511;05235 P001.0506;05422 P004.1303;05554 P001.0507;06222 P001.0512;06474 P001.0508;07019 P001.0493;07137 P001.0494;07415 P001.0495;07505 P001.0496;07572 P001.0497;07656 P001.0498;07830 P001.0499;08030 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-681261) 33554432, degreeTerms% "04701 1;04705 -1;16177 -1;16695 -2;17943 -1;16774 -2;18085 -2;21644 -2;21860 -2;18283 -1;22236 -2;24244 -1;21754 -1;21825 -2;22486 -1;24489 -2;24655 -2;24742 -2;24842 -2;24874 -1;24972 -2;25047 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04705 R001.0445;16177 R001.0382;16695 R001.0383;16695 R001.0384;17943 R001.0385;16774 R001.0386;18085 R001.0387;21644 R001.0388;21860 R001.0389;16774 R001.0390;21644 R001.0391;18085 R001.0392;21860 R001.0393;18283 R001.0394;22236 R001.0395;22236 R001.0396;24244 R001.0397;21754 R001.0398;21825 R001.0399;21825 R001.0400;22486 R001.0401;24489 R001.0402;24655 R001.0403;24742 R001.0404;24842 R001.0405;24489 R001.0406;24742 R001.0407;24655 R001.0408;24842 R001.0409;24874 R001.0410;24972 R001.0411;24972 R001.0412;25047 R001.0413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-758541) 33554432, degreeTerms% "04701 1;04704 -1;16216 -1;16695 -1;16862 -1;17943 -1;17976 -1;18085 -1;21802 -2;21860 -2;21622 -1;21644 -1;22146 -1;22236 -1;24213 -1;24244 -1;18058 -1;21825 -1;18832 -1;22486 -1;24628 -1;24655 -1;24787 -2;24842 -2;24697 -1;24742 -1;24917 -1;24972 -1;25009 -1;25047 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04704 R001.0445;16216 R001.0414;16695 R001.0383;16862 R001.0415;17943 R001.0385;17976 R001.0416;18085 R001.0387;21802 R001.0417;21860 R001.0389;21622 R001.0418;21644 R001.0391;21802 R001.0419;21860 R001.0393;22146 R001.0420;22236 R001.0395;24213 R001.0421;24244 R001.0397;18058 R001.0422;21825 R001.0399;18832 R001.0423;22486 R001.0401;24628 R001.0424;24655 R001.0403;24787 R001.0425;24842 R001.0405;24697 R001.0426;24742 R001.0407;24787 R001.0427;24842 R001.0409;24917 R001.0428;24972 R001.0411;25009 R001.0429;25047 R001.0413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-758541) 33554432, degreeTerms% "04701 1;04704 -1;16216 -1;16695 -1;16862 -1;17943 -1;21622 -1;21644 -1;21802 -2;21860 -2;17976 -1;18085 -1;22146 -1;22236 -1;24213 -1;24244 -1;18058 -1;21825 -1;18832 -1;22486 -1;24697 -1;24742 -1;24787 -2;24842 -2;24628 -1;24655 -1;24917 -1;24972 -1;25009 -1;25047 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04704 R001.0445;16216 R001.0414;16695 R001.0383;16862 R001.0415;17943 R001.0385;17976 R001.0416;18085 R001.0387;21802 R001.0417;21860 R001.0389;21622 R001.0418;21644 R001.0391;21802 R001.0419;21860 R001.0393;22146 R001.0420;22236 R001.0395;24213 R001.0421;24244 R001.0397;18058 R001.0422;21825 R001.0399;18832 R001.0423;22486 R001.0401;24628 R001.0424;24655 R001.0403;24787 R001.0425;24842 R001.0405;24697 R001.0426;24742 R001.0407;24787 R001.0427;24842 R001.0409;24917 R001.0428;24972 R001.0411;25009 R001.0429;25047 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-562177) 67108864, degreeTerms% "04701 1;04703 -1;16674 -1;16774 -1;17976 -1;18085 -1;21622 -1;21644 -1;21802 -1;21860 -1;18201 -1;18283 -1;22146 -2;22236 -2;24213 -1;24244 -1;24463 -1;24489 -1;24628 -1;24655 -1;24697 -1;24742 -1;24787 -1;24842 -1;24857 -1;24874 -1;24917 -2;24972 -2;25009 -1;25047 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04703 R001.0445;16674 R001.0438;16774 R001.0386;17976 R001.0416;18085 R001.0387;21622 R001.0431;21644 R001.0388;21802 R001.0417;21860 R001.0389;18201 R001.0439;18283 R001.0394;22146 R001.0420;22236 R001.0395;22146 R001.0433;22236 R001.0396;24213 R001.0421;24244 R001.0397;24463 R001.0446;24489 R001.0402;24628 R001.0424;24655 R001.0403;24697 R001.0435;24742 R001.0404;24787 R001.0425;24842 R001.0405;24857 R001.0441;24874 R001.0410;24917 R001.0428;24972 R001.0411;24917 R001.0437;24972 R001.0412;25009 R001.0429;25047 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-562177) 67108864, degreeTerms% "04701 1;04703 -1;16674 -1;16774 -1;21622 -1;21644 -1;17976 -1;18085 -1;21802 -1;21860 -1;18201 -1;18283 -1;22146 -2;22236 -2;24213 -1;24244 -1;24463 -1;24489 -1;24697 -1;24742 -1;24628 -1;24655 -1;24787 -1;24842 -1;24857 -1;24874 -1;24917 -2;24972 -2;25009 -1;25047 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04703 R001.0445;16674 R001.0438;16774 R001.0386;17976 R001.0416;18085 R001.0387;21622 R001.0431;21644 R001.0388;21802 R001.0417;21860 R001.0389;18201 R001.0439;18283 R001.0394;22146 R001.0420;22236 R001.0395;22146 R001.0433;22236 R001.0396;24213 R001.0421;24244 R001.0397;24463 R001.0446;24489 R001.0402;24628 R001.0424;24655 R001.0403;24697 R001.0435;24742 R001.0404;24787 R001.0425;24842 R001.0405;24857 R001.0441;24874 R001.0410;24917 R001.0428;24972 R001.0411;24917 R001.0437;24972 R001.0412;25009 R001.0429;25047 R001.0413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-419491) 8388608, degreeTerms% "04701 1;04702 -1;17920 -1;21754 -1;18058 -2;21825 -2;18832 -1;22486 -1;24463 -2;24489 -2;24628 -2;24655 -2;24697 -2;24742 -2;24787 -2;24842 -2;24857 -1;24874 -1;24917 -2;24972 -2;25009 -1;25047 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04702 R001.0445;17920 R001.0444;21754 R001.0398;18058 R001.0422;21825 R001.0399;18058 R001.0434;21825 R001.0400;18832 R001.0423;22486 R001.0401;24463 R001.0446;24489 R001.0402;24628 R001.0424;24655 R001.0403;24697 R001.0435;24742 R001.0404;24787 R001.0425;24842 R001.0405;24463 R001.0443;24489 R001.0406;24697 R001.0426;24742 R001.0407;24628 R001.0436;24655 R001.0408;24787 R001.0427;24842 R001.0409;24857 R001.0441;24874 R001.0410;24917 R001.0428;24972 R001.0411;24917 R001.0437;24972 R001.0412;25009 R001.0429;25047 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3270317) 33554432, degreeTerms% "00057 1;00063 -1;00153 -1;00354 -1;00349 -1;00624 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00063 P001.0442;00153 P001.0448;00349 P001.0445;00354 P001.0449;00624 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1245289) 67108864, degreeTerms% "00057 1;00058 -1;00206 -1;00354 -1;00503 -1;00624 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00058 P001.0442;00206 P001.0450;00354 P001.0449;00503 P001.0446;00624 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3669041) 33554432, degreeTerms% "00057 1;00060 -1;00201 -1;00349 -1;00503 -1;00624 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00060 P001.0442;00201 P001.0444;00349 P001.0445;00503 P001.0446;00624 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2229897) 33554432, degreeTerms% "00142 1;00154 -1;00742 -1;00915 -1;00962 -1;01565 -1;00908 -1;01545 -1;01561 -1;01795 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00154 P001.0448;00742 P001.0584;00908 P001.0585;00915 P001.0586;01545 P001.0587;00962 P001.0588;01561 P001.0589;01565 P001.0590;01795 P001.0591"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (3639157) 67108864, degreeTerms% "00142 1;00145 -1;00776 -1;00915 -1;01317 -1;01565 -1;01297 -1;01545 -1;01714 -1;01795 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00145 P001.0448;00776 P001.0598;00915 P001.0586;01297 P001.0597;01545 P001.0587;01317 P001.0594;01565 P001.0590;01714 P001.0595;01795 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2030273) 33554432, degreeTerms% "00142 1;00143 -1;00831 -1;00962 -1;01317 -1;01565 -1;01313 -1;01561 -1;01714 -1;01795 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00143 P001.0448;00831 P001.0592;00962 P001.0588;01313 P001.0593;01561 P001.0589;01317 P001.0594;01565 P001.0590;01714 P001.0595;01795 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2332553) 67108864, degreeTerms% "00142 1;00148 -1;00769 -1;00908 -1;01297 -1;01545 -1;01313 -1;01561 -1;01714 -1;01795 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00148 P001.0448;00769 P001.0596;00908 P001.0585;01297 P001.0597;01545 P001.0587;01313 P001.0593;01561 P001.0589;01714 P001.0595;01795 P001.0591"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3869291) 67108864, degreeTerms% "00824 1;00835 -1;03819 -1;04799 -1;04031 -1;05314 -1;04105 -1;05590 -1;04603 -1;06517 -1;04796 -1;07163 -1;05312 -1;07536 -1;05589 -1;07686 -1;06516 -1;08049 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00835 P001.0452;03819 P001.0501;04031 P001.0502;04105 P001.0503;04603 P001.0504;04796 P001.0486;05312 P001.0488;05589 P001.0490;06516 P001.0492;04799 P001.0505;05314 P001.0506;05590 P001.0507;06517 P001.0508;07163 P001.0494;07536 P001.0496;07686 P001.0498;08049 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-325791) 16777216, degreeTerms% "00824 1;00825 -1;04711 -1;04799 -1;05022 -1;05314 -1;05424 -1;05590 -1;06265 -1;06517 -1;07045 -1;07163 -1;07446 -1;07536 -1;07602 -1;07686 -1;07849 -1;08049 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00825 P001.0452;04711 P004.1525;04799 P001.0505;05022 P001.0511;05314 P001.0506;05424 P001.0514;05590 P001.0507;06265 P001.0512;06517 P001.0508;07045 P001.0493;07163 P001.0494;07446 P001.0495;07536 P001.0496;07602 P001.0497;07686 P001.0498;07849 P001.0499;08049 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1244057) 33554432, degreeTerms% "00824 1;00831 -1;03889 -1;04031 -1;05022 -1;05314 -1;04521 -1;04603 -1;06265 -1;06517 -1;05020 -1;05312 -1;07446 -1;07536 -1;06264 -1;06516 -1;07849 -1;08049 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00831 P001.0452;03889 P001.0509;04031 P001.0502;04521 P001.0510;04603 P001.0504;05020 P001.0487;05312 P001.0488;06264 P001.0491;06516 P001.0492;05022 P001.0511;05314 P001.0506;06265 P001.0512;06517 P001.0508;07446 P001.0495;07536 P001.0496;07849 P001.0499;08049 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3109371) 67108864, degreeTerms% "00824 1;00828 -1;03930 -1;04105 -1;05424 -1;05590 -1;04521 -1;04603 -1;06265 -1;06517 -1;05422 -1;05589 -1;07602 -1;07686 -1;06264 -1;06516 -1;07849 -1;08049 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00828 P001.0452;03930 P001.0513;04105 P001.0503;04521 P001.0510;04603 P001.0504;05422 P001.0489;05589 P001.0490;06264 P001.0491;06516 P001.0492;05424 P001.0514;05590 P001.0507;06265 P001.0512;06517 P001.0508;07602 P001.0497;07686 P001.0498;07849 P001.0499;08049 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6866941) 67108864, degreeTerms% "00824 1;00826 -1;04707 -1;04796 -1;07045 -1;07163 -1;05020 -1;05312 -1;07446 -1;07536 -1;05422 -1;05589 -1;07602 -1;07686 -1;06264 -1;06516 -1;07849 -1;08049 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00826 P001.0452;04707 P001.0485;04796 P001.0486;05020 P001.0487;05312 P001.0488;05422 P001.0489;05589 P001.0490;06264 P001.0491;06516 P001.0492;07045 P001.0493;07163 P001.0494;07446 P001.0495;07536 P001.0496;07602 P001.0497;07686 P001.0498;07849 P001.0499;08049 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3197829) 33554432, degreeTerms% "00200 1;00210 -1;00780 -1;01156 -1;01324 -1;02080 -1;01874 -1;02117 -1;02656 -1;03044 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00210 P001.0464;00780 P001.0452;01156 P001.0453;01324 P001.0454;02080 P001.0455;01874 P001.0456;02117 P001.0457;02656 P001.0458;03044 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4353093) 67108864, degreeTerms% "00200 1;00206 -1;00793 -1;01156 -1;01859 -1;02080 -1;01336 -1;02117 -1;02699 -1;03044 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00206 P001.0464;00793 P001.0465;01156 P001.0453;01859 P001.0461;02080 P001.0455;01336 P001.0466;02117 P001.0457;02699 P001.0463;03044 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1922205) 33554432, degreeTerms% "00200 1;00203 -1;01033 -1;01324 -1;01859 -1;02080 -1;02535 -1;02656 -1;02699 -1;03044 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00203 P001.0464;01033 P001.0460;01324 P001.0454;01859 P001.0461;02080 P001.0455;02535 P001.0467;02656 P001.0458;02699 P001.0463;03044 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (5223205) 67108864, degreeTerms% "00200 1;00201 -1;01043 -1;01874 -1;01336 -1;02117 -1;02535 -1;02656 -1;02699 -1;03044 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00201 P001.0464;01043 P001.0468;01874 P001.0456;01336 P001.0466;02117 P001.0457;02535 P001.0467;02656 P001.0458;02699 P001.0463;03044 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (916387) 67108864, degreeTerms% "00766 1;00781 -1;03801 -1;03980 -1;04767 -1;05237 -1;04080 -1;04572 -1;05555 -1;06475 -1;04758 -1;05228 -1;07136 -1;07504 -1;05547 -1;06467 -1;07655 -1;08029 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00781 P001.0452;03801 P004.1366;03980 P001.0502;04080 P001.0503;04572 P001.0504;04758 P001.0486;05228 P001.0488;05547 P001.0490;06467 P001.0492;04767 R001.0380;05237 P001.0506;05555 P001.0507;06475 P001.0508;07136 P001.0494;07504 P001.0496;07655 P001.0498;08029 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-964581) 16777216, degreeTerms% "00766 1;00776 -1;03877 -1;03980 -1;05004 -1;05237 -1;04498 -1;04572 -1;06223 -1;06475 -1;04995 -1;05228 -1;07414 -1;07504 -1;06215 -1;06467 -1;07829 -1;08029 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00776 P001.0452;03877 P001.0509;03980 P001.0502;04498 P001.0510;04572 P001.0504;04995 P001.0487;05228 P001.0488;06215 P001.0491;06467 P001.0492;05004 P001.0511;05237 P001.0506;06223 P001.0512;06475 P001.0508;07414 P001.0495;07504 P001.0496;07829 P001.0499;08029 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2194565) 67108864, degreeTerms% "00766 1;00767 -1;04710 -1;04767 -1;05004 -1;05237 -1;05423 -1;05555 -1;06223 -1;06475 -1;07018 -1;07136 -1;07414 -1;07504 -1;07571 -1;07655 -1;07829 -1;08029 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00767 P001.0452;04710 P001.0515;04767 R001.0380;05004 P001.0511;05237 P001.0506;05423 P004.1303;05555 P001.0507;06223 P001.0512;06475 P001.0508;07018 P001.0493;07136 P001.0494;07414 P001.0495;07504 P001.0496;07571 P001.0497;07655 P001.0498;07829 P001.0499;08029 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1324339) 33554432, degreeTerms% "00766 1;00772 -1;03904 -1;04080 -1;04498 -1;04572 -1;05423 -1;05555 -1;06223 -1;06475 -1;05417 -1;05547 -1;06215 -1;06467 -1;07571 -1;07655 -1;07829 -1;08029 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00772 P001.0452;03904 P001.0513;04080 P001.0503;04498 P001.0510;04572 P001.0504;05417 P001.0489;05547 P001.0490;06215 P001.0491;06467 P001.0492;05423 P004.1303;05555 P001.0507;06223 P001.0512;06475 P001.0508;07571 P001.0497;07655 P001.0498;07829 P001.0499;08029 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6005905) 67108864, degreeTerms% "00766 1;00769 -1;04702 -1;04758 -1;04995 -1;05228 -1;07018 -1;07136 -1;07414 -1;07504 -1;05417 -1;05547 -1;06215 -1;06467 -1;07571 -1;07655 -1;07829 -1;08029 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00769 P001.0452;04702 P001.0522;04758 P001.0486;04995 P001.0487;05228 P001.0488;05417 P001.0489;05547 P001.0490;06215 P001.0491;06467 P001.0492;07018 P001.0493;07136 P001.0494;07414 P001.0495;07504 P001.0496;07571 P001.0497;07655 P001.0498;07829 P001.0499;08029 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5849967) 67108864, degreeTerms% "04706 1;04712 -1;16178 -1;16697 -1;16703 -1;17945 -1;16775 -1;18086 -1;21645 -1;21861 -1;16780 -1;21651 -1;18099 -1;21876 -1;18284 -1;22237 -1;22244 -1;24245 -1;21756 -1;21828 -1;21846 -1;22490 -1;24490 -1;24656 -1;24743 -1;24843 -1;24496 -1;24747 -1;24663 -1;24847 -1;24875 -1;24973 -1;24977 -1;25048 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04712 R001.0381;16178 R001.0382;16697 R001.0383;16703 R001.0384;17945 R001.0385;16775 R001.0386;18086 R001.0387;21645 R001.0388;21861 R001.0389;16780 R001.0390;21651 R001.0391;18099 R001.0392;21876 R001.0393;18284 R001.0394;22237 R001.0395;22244 R001.0396;24245 R001.0397;21756 R001.0398;21828 R001.0399;21846 R001.0400;22490 R001.0401;24490 R001.0402;24656 R001.0403;24743 R001.0404;24843 R001.0405;24496 R001.0406;24747 R001.0407;24663 R001.0408;24847 R001.0409;24875 R001.0410;24973 R001.0411;24977 R001.0412;25048 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1335849) 33554432, degreeTerms% "04706 1;04711 -1;16217 -1;16697 -1;16865 -1;17945 -1;17977 -1;18086 -1;21803 -1;21861 -1;21628 -1;21651 -1;21807 -1;21876 -1;22147 -1;22237 -1;24214 -1;24245 -1;18060 -1;21828 -1;18835 -1;22490 -1;24629 -1;24656 -1;24788 -1;24843 -1;24702 -1;24747 -1;24792 -1;24847 -1;24918 -1;24973 -1;25010 -1;25048 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04711 R001.0381;16217 R001.0414;16697 R001.0383;16865 R001.0415;17945 R001.0385;17977 R001.0416;18086 R001.0387;21803 R001.0417;21861 R001.0389;21628 R001.0418;21651 R001.0391;21807 R001.0419;21876 R001.0393;22147 R001.0420;22237 R001.0395;24214 R001.0421;24245 R001.0397;18060 R001.0422;21828 R001.0399;18835 R001.0423;22490 R001.0401;24629 R001.0424;24656 R001.0403;24788 R001.0425;24843 R001.0405;24702 R001.0426;24747 R001.0407;24792 R001.0427;24847 R001.0409;24918 R001.0428;24973 R001.0411;25010 R001.0429;25048 R001.0413"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (44129) 8388608, degreeTerms% "04706 1;04710 -1;16225 -1;16703 -1;16865 -1;17945 -1;21623 -1;21645 -1;21803 -1;21861 -1;17980 -1;18099 -1;21807 -1;21876 -1;22154 -1;22244 -1;24214 -1;24245 -1;18075 -1;21846 -1;18835 -1;22490 -1;24698 -1;24743 -1;24788 -1;24843 -1;24636 -1;24663 -1;24792 -1;24847 -1;24922 -1;24977 -1;25010 -1;25048 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04710 R001.0381;16225 R001.0430;16703 R001.0384;16865 R001.0415;17945 R001.0385;21623 R001.0431;21645 R001.0388;21803 R001.0417;21861 R001.0389;17980 R001.0432;18099 R001.0392;21807 R001.0419;21876 R001.0393;22154 R001.0433;22244 R001.0396;24214 R001.0421;24245 R001.0397;18075 R001.0434;21846 R001.0400;18835 R001.0423;22490 R001.0401;24698 R001.0435;24743 R001.0404;24788 R001.0425;24843 R001.0405;24636 R001.0436;24663 R001.0408;24792 R001.0427;24847 R001.0409;24922 R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4847859) 67108864, degreeTerms% "04706 1;04709 -1;16675 -1;16775 -1;17977 -1;18086 -1;21623 -1;21645 -1;21803 -1;21861 -1;18202 -1;18284 -1;22147 -1;22237 -1;22154 -1;22244 -1;24214 -1;24245 -1;24463 -1;24490 -1;24629 -1;24656 -1;24698 -1;24743 -1;24788 -1;24843 -1;24858 -1;24875 -1;24918 -1;24973 -1;24922 -1;24977 -1;25010 -1;25048 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04709 R001.0381;16675 R001.0438;16775 R001.0386;17977 R001.0416;18086 R001.0387;21623 R001.0431;21645 R001.0388;21803 R001.0417;21861 R001.0389;18202 R001.0439;18284 R001.0394;22147 R001.0420;22237 R001.0395;22154 R001.0433;22244 R001.0396;24214 R001.0421;24245 R001.0397;24463 R001.0440;24490 R001.0402;24629 R001.0424;24656 R001.0403;24698 R001.0435;24743 R001.0404;24788 R001.0425;24843 R001.0405;24858 R001.0441;24875 R001.0410;24918 R001.0428;24973 R001.0411;24922 R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (7834951) 67108864, degreeTerms% "04706 1;04708 -1;16680 -1;16780 -1;21628 -1;21651 -1;17980 -1;18099 -1;21807 -1;21876 -1;18202 -1;18284 -1;22147 -1;22237 -1;22154 -1;22244 -1;24214 -1;24245 -1;24468 -1;24496 -1;24702 -1;24747 -1;24636 -1;24663 -1;24792 -1;24847 -1;24858 -1;24875 -1;24918 -1;24973 -1;24922 -1;24977 -1;25010 -1;25048 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04708 R001.0381;16680 R001.0442;16780 R001.0390;21628 R001.0418;21651 R001.0391;17980 R001.0432;18099 R001.0392;21807 R001.0419;21876 R001.0393;18202 R001.0439;18284 R001.0394;22147 R001.0420;22237 R001.0395;22154 R001.0433;22244 R001.0396;24214 R001.0421;24245 R001.0397;24468 R001.0447;24496 R001.0406;24702 R001.0426;24747 R001.0407;24636 R001.0436;24663 R001.0408;24792 R001.0427;24847 R001.0409;24858 R001.0441;24875 R001.0410;24918 R001.0428;24973 R001.0411;24922 R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (555021) 33554432, degreeTerms% "04706 1;04707 -1;17920 -1;21756 -1;18060 -1;21828 -1;18075 -1;21846 -1;18835 -1;22490 -1;24463 -1;24490 -1;24629 -1;24656 -1;24698 -1;24743 -1;24788 -1;24843 -1;24468 -1;24496 -1;24702 -1;24747 -1;24636 -1;24663 -1;24792 -1;24847 -1;24858 -1;24875 -1;24918 -1;24973 -1;24922 -1;24977 -1;25010 -1;25048 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04707 R001.0381;17920 R001.0448;21756 R001.0398;18060 R001.0422;21828 R001.0399;18075 R001.0434;21846 R001.0400;18835 R001.0423;22490 R001.0401;24463 R001.0440;24490 R001.0402;24629 R001.0424;24656 R001.0403;24698 R001.0435;24743 R001.0404;24788 R001.0425;24843 R001.0405;24468 R001.0447;24496 R001.0406;24702 R001.0426;24747 R001.0407;24636 R001.0436;24663 R001.0408;24792 R001.0427;24847 R001.0409;24858 R001.0441;24875 R001.0410;24918 R001.0428;24973 R001.0411;24922 R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00049 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-764217) 16777216, degreeTerms% "00049 1;00050 -1;00196 -1;00344 -1;00491 -1;00612 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00050 P001.0442;00196 P001.0450;00344 P001.0449;00491 P001.0446;00612 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00049 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (162209) 4194304, degreeTerms% "00049 1;00058 -1;00144 -1;00344 -1;00330 -1;00612 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00058 P001.0442;00144 P001.0448;00330 P001.0445;00344 P001.0449;00612 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00049 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-919501) 67108864, degreeTerms% "00049 1;00053 -1;00182 -1;00491 -1;00330 -1;00612 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00053 P001.0442;00182 P001.0444;00330 P001.0445;00491 P001.0446;00612 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-924141) 67108864, degreeTerms% "00193 1;00198 -1;00798 -1;01153 -1;01857 -1;02077 -1;01346 -1;02123 -1;02712 -1;03042 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00198 P001.0464;00798 P002.0641;01153 P001.0453;01857 P002.0640;02077 P001.0455;01346 P001.0466;02123 P001.0457;02712 P001.0463;03042 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03888
end
