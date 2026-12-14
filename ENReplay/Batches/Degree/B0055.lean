module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31417) 33554432, degreeTerms% "04571 1;04576 -1;16439 -1;16582 -1;17753 -1;17826 -1;17788 -1;17869 -1;21574 -1;21595 -1;22228 -1;22283 -1;22811 -1;22853 -1;22957 -1;23023 -1;23330 -1;23381 -1;22229 -1;22284 -1;22812 -1;22854 -1;22958 -1;23024 -1;23331 -1;23382 -1;23691 -1;23739 -1;23915 -1;23939 -1;23958 -1;23991 -1;24041 -1;24086 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04576 P003.0967;16439 R000.0269;16582 R000.0238;17753 R000.0270;17826 R000.0240;17788 R000.0271;17869 R000.0242;21574 R000.0272;21595 R000.0244;22228 R000.0273;22283 R000.0246;22811 R000.0274;22853 R000.0248;22957 R000.0275;23023 R000.0250;23330 R000.0276;23381 R000.0252;22229 R000.0277;22284 R000.0254;22812 R000.0278;22854 R000.0256;22958 R000.0279;23024 R000.0258;23331 R000.0280;23382 R000.0260;23691 R000.0281;23739 R000.0262;23915 R000.0282;23939 R000.0264;23958 R000.0283;23991 R000.0266;24041 R000.0284;24086 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-113975) 16777216, degreeTerms% "04571 1;04575 -1;16445 -1;16589 -1;17753 -1;17826 -1;17795 -1;17875 -1;21574 -1;21595 -1;22236 -1;22291 -1;22811 -1;22853 -1;22966 -1;23032 -1;23330 -1;23381 -1;22237 -1;22292 -1;22812 -1;22854 -1;22967 -1;23033 -1;23331 -1;23382 -1;23698 -1;23746 -1;23915 -1;23939 -1;23966 -1;23999 -1;24041 -1;24086 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04575 P003.0967;16445 R000.0285;16589 R000.0239;17753 R000.0270;17826 R000.0240;17795 R000.0286;17875 R000.0243;21574 R000.0272;21595 R000.0244;22236 R000.0287;22291 R000.0247;22811 R000.0274;22853 R000.0248;22966 R000.0288;23032 R000.0251;23330 R000.0276;23381 R000.0252;22237 R000.0289;22292 R000.0255;22812 R000.0278;22854 R000.0256;22967 R000.0290;23033 R000.0259;23331 R000.0280;23382 R000.0260;23698 R000.0291;23746 R000.0263;23915 R000.0282;23939 R000.0264;23966 R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1346987) 33554432, degreeTerms% "04571 1;04574 -1;16468 -1;16619 -1;17788 -1;17869 -1;17795 -1;17875 -1;21574 -1;21595 -1;22328 -1;22367 -1;22957 -1;23023 -1;22966 -1;23032 -1;23330 -1;23381 -1;22329 -1;22368 -1;22958 -1;23024 -1;22967 -1;23033 -1;23331 -1;23382 -1;23778 -1;23812 -1;23958 -1;23991 -1;23966 -1;23999 -1;24041 -1;24086 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04574 P003.0967;16468 R000.0293;16619 R000.0241;17788 R000.0271;17869 R000.0242;17795 R000.0286;17875 R000.0243;21574 R000.0272;21595 R000.0244;22328 R000.0294;22367 R000.0249;22957 R000.0275;23023 R000.0250;22966 R000.0288;23032 R000.0251;23330 R000.0276;23381 R000.0252;22329 R000.0295;22368 R000.0257;22958 R000.0279;23024 R000.0258;22967 R000.0290;23033 R000.0259;23331 R000.0280;23382 R000.0260;23778 R000.0296;23812 R000.0265;23958 R000.0283;23991 R000.0266;23966 R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (868423) 67108864, degreeTerms% "04571 1;04573 -1;21644 -1;21709 -1;22228 -1;22283 -1;22236 -1;22291 -1;22811 -1;22853 -1;22328 -1;22367 -1;22957 -1;23023 -1;22966 -1;23032 -1;23330 -1;23381 -1;23528 -1;23555 -1;23691 -1;23739 -1;23698 -1;23746 -1;23915 -1;23939 -1;23778 -1;23812 -1;23958 -1;23991 -1;23966 -1;23999 -1;24041 -1;24086 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04573 P003.0967;21644 R000.0298;21709 R000.0245;22228 R000.0273;22283 R000.0246;22236 R000.0287;22291 R000.0247;22811 R000.0274;22853 R000.0248;22328 R000.0294;22367 R000.0249;22957 R000.0275;23023 R000.0250;22966 R000.0288;23032 R000.0251;23330 R000.0276;23381 R000.0252;23528 R000.0299;23555 R000.0261;23691 R000.0281;23739 R000.0262;23698 R000.0291;23746 R000.0263;23915 R000.0282;23939 R000.0264;23778 R000.0296;23812 R000.0265;23958 R000.0283;23991 R000.0266;23966 R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-715455) 16777216, degreeTerms% "04571 1;04572 -1;21651 -1;21717 -1;22229 -1;22284 -1;22237 -1;22292 -1;22812 -1;22854 -1;22329 -1;22368 -1;22958 -1;23024 -1;22967 -1;23033 -1;23331 -1;23382 -1;23528 -1;23555 -1;23691 -1;23739 -1;23698 -1;23746 -1;23915 -1;23939 -1;23778 -1;23812 -1;23958 -1;23991 -1;23966 -1;23999 -1;24041 -1;24086 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04572 P003.0967;21651 R000.0301;21717 R000.0253;22229 R000.0277;22284 R000.0254;22237 R000.0289;22292 R000.0255;22812 R000.0278;22854 R000.0256;22329 R000.0295;22368 R000.0257;22958 R000.0279;23024 R000.0258;22967 R000.0290;23033 R000.0259;23331 R000.0280;23382 R000.0260;23528 R000.0299;23555 R000.0261;23691 R000.0281;23739 R000.0262;23698 R000.0291;23746 R000.0263;23915 R000.0282;23939 R000.0264;23778 R000.0296;23812 R000.0265;23958 R000.0283;23991 R000.0266;23966 R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.More.x4_635_5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-148991) 16777216, degreeTerms% "00547 1;00549 -1;02106 -1;02813 -1;02870 -1;03295 -1;03217 -1;03553 -1;03566 -1;03670 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00549 P001.0478;02106 P002.0780;02813 P002.0777;02870 P002.0770;03295 P002.0771;03217 P002.0781;03553 P002.0779;03566 P002.0774;03670 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1697249) 67108864, degreeTerms% "00547 1;00565 -1;01471 -1;02813 -1;01765 -1;03295 -1;02842 -1;03553 -1;03309 -1;03670 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00565 P001.0478;01471 P002.0776;01765 P002.0769;02813 P002.0777;03295 P002.0771;02842 P002.0778;03309 P002.0773;03553 P002.0779;03670 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1488455) 67108864, degreeTerms% "00547 1;00555 -1;01508 -1;02870 -1;01765 -1;03295 -1;02884 -1;03566 -1;03309 -1;03670 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00555 P001.0478;01508 P002.0768;01765 P002.0769;02870 P002.0770;03295 P002.0771;02884 P002.0772;03309 P002.0773;03566 P002.0774;03670 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-379075) 16777216, degreeTerms% "00547 1;00548 -1;02223 -1;03217 -1;02842 -1;03553 -1;02884 -1;03566 -1;03309 -1;03670 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00548 P001.0478;02223 P002.0814;02842 P002.0778;02884 P002.0772;03309 P002.0773;03217 P002.0781;03553 P002.0779;03566 P002.0774;03670 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-932003) 33554432, degreeTerms% "02101 1;02106 -1;04583 -1;06437 -1;06486 -1;08941 -1;06709 -1;09209 -1;09250 -1;12161 -1;12394 -1;12597 -1;12618 -1;13398 -1;12928 -1;13714 -1;13761 -1;14266 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02106 P003.0966;04583 P003.0967;06437 P003.0968;06486 P003.0969;08941 P003.0970;06709 P003.0971;09209 P003.0972;09250 P003.0973;12161 P003.0974;12394 P003.0975;12597 P003.0976;12618 P003.1002;13398 P003.0978;12928 P003.0979;13714 P003.0980;13761 P003.0981;14266 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1146175) 67108864, degreeTerms% "02101 1;02105 -1;05225 -1;06437 -1;07482 -1;08941 -1;08690 -1;09209 -1;12041 -1;12161 -1;09809 -1;12597 -1;10979 -1;13398 -1;13511 -1;13714 -1;13990 -1;14266 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02105 P003.0966;05225 P003.0983;06437 P003.0968;07482 P003.0984;08941 P003.0970;08690 P003.0985;09209 P003.0972;12041 P003.0986;12161 P003.0974;09809 P003.0987;12597 P003.0976;10979 P003.0988;13398 P003.0978;13511 P003.0989;13714 P003.0980;13990 P003.0990;14266 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-194197) 67108864, degreeTerms% "02101 1;02104 -1;05288 -1;06486 -1;07482 -1;08941 -1;08739 -1;09250 -1;12041 -1;12161 -1;09830 -1;12618 -1;10979 -1;13398 -1;13558 -1;13761 -1;13990 -1;14266 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02104 P003.0966;05288 P003.0991;06486 P003.0969;07482 P003.0984;08941 P003.0970;08739 P003.0992;09250 P003.0973;12041 P003.0986;12161 P003.0974;09830 P003.0993;12618 P003.1002;10979 P003.0988;13398 P003.0978;13558 P003.0994;13761 P003.0981;13990 P003.0990;14266 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1076967) 33554432, degreeTerms% "02101 1;02103 -1;05863 -1;06709 -1;08690 -1;09209 -1;08739 -1;09250 -1;12041 -1;12161 -1;12795 -1;12928 -1;13511 -1;13714 -1;13558 -1;13761 -1;13990 -1;14266 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02103 P003.0966;05863 P003.0995;06709 P003.0971;08690 P003.0985;09209 P003.0972;08739 P003.0992;09250 P003.0973;12041 P003.0986;12161 P003.0974;12795 P003.0996;12928 P003.0979;13511 P003.0989;13714 P003.0980;13558 P003.0994;13761 P003.0981;13990 P003.0990;14266 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-634391) 67108864, degreeTerms% "02101 1;02102 -1;08605 -1;12394 -1;09809 -1;12597 -1;09830 -1;12618 -1;10979 -1;13398 -1;12795 -1;12928 -1;13511 -1;13714 -1;13558 -1;13761 -1;13990 -1;14266 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02102 P003.0966;08605 P003.0997;12394 P003.0975;09809 P003.0987;12597 P003.0976;09830 P003.0993;12618 P003.1002;10979 P003.0988;13398 P003.0978;12795 P003.0996;12928 P003.0979;13511 P003.0989;13714 P003.0980;13558 P003.0994;13761 P003.0981;13990 P003.0990;14266 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-166011) 67108864, degreeTerms% "04578 1;04583 -1;16155 -1;16583 -1;16590 -1;17827 -1;16623 -1;17871 -1;17877 -1;21596 -1;21719 -2;22287 -2;22295 -2;22858 -2;22373 -2;23029 -2;23038 -2;23387 -2;23557 -1;23742 -1;23749 -1;23943 -1;23817 -1;23996 -1;24003 -1;24087 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04583 P003.0967;16155 R000.0237;16583 R000.0238;16590 R000.0239;17827 R000.0240;16623 R000.0241;17871 R000.0242;17877 R000.0243;21596 R000.0244;21719 R000.0245;22287 R000.0246;22295 R000.0247;22858 R000.0248;22373 R000.0249;23029 R000.0250;23038 R000.0251;23387 R000.0252;21719 R000.0253;22287 R000.0254;22295 R000.0255;22858 R000.0256;22373 R000.0257;23029 R000.0258;23038 R000.0259;23387 R000.0260;23557 R000.0261;23742 R000.0262;23749 R000.0263;23943 R000.0264;23817 R000.0265;23996 R000.0266;24003 R000.0267;24087 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-130745) 67108864, degreeTerms% "04578 1;04582 -1;16440 -1;16583 -1;17754 -1;17827 -1;17790 -1;17871 -1;21575 -1;21596 -1;22232 -2;22287 -2;22816 -2;22858 -2;22963 -2;23029 -2;23336 -2;23387 -2;23694 -1;23742 -1;23919 -1;23943 -1;23963 -1;23996 -1;24042 -1;24087 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04582 P003.0967;16440 R000.0269;16583 R000.0238;17754 R000.0270;17827 R000.0240;17790 R000.0271;17871 R000.0242;21575 R000.0272;21596 R000.0244;22232 R000.0273;22287 R000.0246;22816 R000.0274;22858 R000.0248;22963 R000.0275;23029 R000.0250;23336 R000.0276;23387 R000.0252;22232 R000.0277;22287 R000.0254;22816 R000.0278;22858 R000.0256;22963 R000.0279;23029 R000.0258;23336 R000.0280;23387 R000.0260;23694 R000.0281;23742 R000.0262;23919 R000.0282;23943 R000.0264;23963 R000.0283;23996 R000.0266;24042 R000.0284;24087 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-391749) 67108864, degreeTerms% "04578 1;04581 -1;16446 -1;16590 -1;17754 -1;17827 -1;17797 -1;17877 -1;21575 -1;21596 -1;22240 -2;22295 -2;22816 -2;22858 -2;22972 -2;23038 -2;23336 -2;23387 -2;23701 -1;23749 -1;23919 -1;23943 -1;23970 -1;24003 -1;24042 -1;24087 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04581 P003.0967;16446 R000.0285;16590 R000.0239;17754 R000.0270;17827 R000.0240;17797 R000.0286;17877 R000.0243;21575 R000.0272;21596 R000.0244;22240 R000.0287;22295 R000.0247;22816 R000.0274;22858 R000.0248;22972 R000.0288;23038 R000.0251;23336 R000.0276;23387 R000.0252;22240 R000.0289;22295 R000.0255;22816 R000.0278;22858 R000.0256;22972 R000.0290;23038 R000.0259;23336 R000.0280;23387 R000.0260;23701 R000.0291;23749 R000.0263;23919 R000.0282;23943 R000.0264;23970 R000.0292;24003 R000.0267;24042 R000.0284;24087 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-85135) 67108864, degreeTerms% "04578 1;04580 -1;16472 -1;16623 -1;17790 -1;17871 -1;17797 -1;17877 -1;21575 -1;21596 -1;22334 -2;22373 -2;22963 -2;23029 -2;22972 -2;23038 -2;23336 -2;23387 -2;23783 -1;23817 -1;23963 -1;23996 -1;23970 -1;24003 -1;24042 -1;24087 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04580 P003.0967;16472 R000.0293;16623 R000.0241;17790 R000.0271;17871 R000.0242;17797 R000.0286;17877 R000.0243;21575 R000.0272;21596 R000.0244;22334 R000.0294;22373 R000.0249;22963 R000.0275;23029 R000.0250;22972 R000.0288;23038 R000.0251;23336 R000.0276;23387 R000.0252;22334 R000.0295;22373 R000.0257;22963 R000.0279;23029 R000.0258;22972 R000.0290;23038 R000.0259;23336 R000.0280;23387 R000.0260;23783 R000.0296;23817 R000.0265;23963 R000.0283;23996 R000.0266;23970 R000.0292;24003 R000.0267;24042 R000.0284;24087 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-94195) 33554432, degreeTerms% "04578 1;04579 -1;21653 -1;21719 -1;22232 -1;22287 -1;22240 -1;22295 -1;22816 -1;22858 -1;22334 -1;22373 -1;22963 -1;23029 -1;22972 -1;23038 -1;23336 -1;23387 -1;23530 -1;23557 -1;23694 -1;23742 -1;23701 -1;23749 -1;23919 -1;23943 -1;23783 -1;23817 -1;23963 -1;23996 -1;23970 -1;24003 -1;24042 -1;24087 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04579 R000.0297;21653 R000.0298;21719 R000.0245;22232 R000.0273;22287 R000.0246;22240 R000.0287;22295 R000.0247;22816 R000.0274;22858 R000.0248;22334 R000.0294;22373 R000.0249;22963 R000.0275;23029 R000.0250;22972 R000.0288;23038 R000.0251;23336 R000.0276;23387 R000.0252;23530 R000.0299;23557 R000.0261;23694 R000.0281;23742 R000.0262;23701 R000.0291;23749 R000.0263;23919 R000.0282;23943 R000.0264;23783 R000.0296;23817 R000.0265;23963 R000.0283;23996 R000.0266;23970 R000.0292;24003 R000.0267;24042 R000.0284;24087 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-94195) 33554432, degreeTerms% "04578 1;04579 -1;21653 -1;21719 -1;22232 -1;22287 -1;22240 -1;22295 -1;22816 -1;22858 -1;22334 -1;22373 -1;22963 -1;23029 -1;22972 -1;23038 -1;23336 -1;23387 -1;23530 -1;23557 -1;23694 -1;23742 -1;23701 -1;23749 -1;23919 -1;23943 -1;23783 -1;23817 -1;23963 -1;23996 -1;23970 -1;24003 -1;24042 -1;24087 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-36317) 2097152, degreeTerms% "00612 1;00613 -1;02127 -1;02833 -1;03043 -1;03381 -1;03161 -1;03542 -1;03618 -1;03720 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00613 P001.0478;02127 P002.0814;02833 P002.0820;03043 P002.0772;03381 P002.0773;03161 P002.0781;03542 P002.0813;03618 P002.0774;03720 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (78775) 33554432, degreeTerms% "00612 1;00625 -1;01546 -1;02833 -1;01796 -1;03381 -1;02824 -1;03542 -1;03374 -1;03720 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00625 P001.0478;01546 P002.0776;01796 P002.0769;02824 P002.0817;03374 P002.0771;02833 P002.0820;03381 P002.0773;03542 P002.0813;03720 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2155673) 67108864, degreeTerms% "00612 1;00618 -1;01683 -1;03043 -1;01796 -1;03381 -1;03036 -1;03618 -1;03374 -1;03720 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00618 P001.0478;01683 P002.0768;01796 P002.0769;03036 P002.0770;03374 P002.0771;03043 P002.0772;03381 P002.0773;03618 P002.0774;03720 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2232589) 67108864, degreeTerms% "00612 1;00615 -1;02112 -1;03161 -1;02824 -1;03542 -1;03036 -1;03618 -1;03374 -1;03720 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00615 P001.0478;02112 P002.0780;02824 P002.0817;03036 P002.0770;03374 P002.0771;03161 P002.0781;03542 P002.0813;03618 P002.0774;03720 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (100057) 33554432, degreeTerms% "02122 1;02127 -1;04589 -1;06444 -1;06507 -1;08955 -1;06688 -1;09202 -1;09264 -1;12167 -1;12400 -1;12661 -1;12709 -1;13430 -1;12914 -1;13707 -1;13768 -1;14273 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02127 P003.0966;04589 P003.0967;06444 P003.0968;06507 P003.0969;08955 P003.0970;06688 P003.0971;09202 P003.0972;09264 P003.0973;12167 P003.0974;12400 P003.0975;12661 P003.0976;12709 P003.0977;13430 P003.0978;12914 P003.0979;13707 P003.0980;13768 P003.0981;14273 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-727115) 33554432, degreeTerms% "02122 1;02126 -1;05232 -1;06444 -1;07507 -1;08955 -1;08683 -1;09202 -1;12048 -1;12167 -1;09872 -1;12661 -1;11011 -1;13430 -1;13504 -1;13707 -1;13997 -1;14273 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02126 P003.0966;05232 P003.0983;06444 P003.0968;07507 P003.0984;08955 P003.0970;08683 P003.0985;09202 P003.0972;12048 P003.0986;12167 P003.0974;09872 P003.0987;12661 P003.0976;11011 P003.0988;13430 P003.0978;13504 P003.0989;13707 P003.0980;13997 P003.0990;14273 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-150819) 8388608, degreeTerms% "02122 1;02125 -1;05386 -1;06507 -1;07507 -1;08955 -1;08753 -1;09264 -1;12048 -1;12167 -1;09991 -1;12709 -1;11011 -1;13430 -1;13565 -1;13768 -1;13997 -1;14273 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02125 P003.0966;05386 P003.0991;06507 P003.0969;07507 P003.0984;08955 P003.0970;08753 P003.0992;09264 P003.0973;12048 P003.0986;12167 P003.0974;09991 P003.0993;12709 P003.0977;11011 P003.0988;13430 P003.0978;13565 P003.0994;13768 P003.0981;13997 P003.0990;14273 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (77733) 33554432, degreeTerms% "02122 1;02124 -1;05845 -1;06688 -1;08683 -1;09202 -1;08753 -1;09264 -1;12048 -1;12167 -1;12784 -1;12914 -1;13504 -1;13707 -1;13565 -1;13768 -1;13997 -1;14273 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02124 P003.0966;05845 P003.1006;06688 P003.0971;08683 P003.0985;09202 P003.0972;08753 P003.0992;09264 P003.0973;12048 P003.0986;12167 P003.0974;12784 P003.1003;12914 P003.0979;13504 P003.0989;13707 P003.0980;13565 P003.0994;13768 P003.0981;13997 P003.0990;14273 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (23107) 8388608, degreeTerms% "02122 1;02123 -1;08626 -1;12400 -1;09872 -1;12661 -1;09991 -1;12709 -1;11011 -1;13430 -1;12784 -1;12914 -1;13504 -1;13707 -1;13565 -1;13768 -1;13997 -1;14273 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02123 P003.0966;08626 P003.0997;12400 P003.0975;09872 P003.0987;12661 P003.0976;09991 P003.0993;12709 P003.0977;11011 P003.0988;13430 P003.0978;12784 P003.1003;12914 P003.0979;13504 P003.0989;13707 P003.0980;13565 P003.0994;13768 P003.0981;13997 P003.0990;14273 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (42271) 33554432, degreeTerms% "04584 1;04589 -1;16156 -1;16584 -1;16593 -1;17829 -1;16620 -1;17870 -1;17879 -1;21597 -1;21720 -2;22288 -2;22297 -2;22859 -2;22371 -2;23028 -2;23039 -2;23388 -2;23558 -1;23743 -1;23751 -1;23944 -1;23815 -1;23995 -1;24004 -1;24088 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04589 P003.0967;16156 R000.0237;16584 R000.0238;16593 R000.0239;17829 R000.0240;16620 R000.0241;17870 R000.0242;17879 R000.0243;21597 R000.0244;21720 R000.0245;22288 R000.0246;22297 R000.0247;22859 R000.0248;22371 R000.0249;23028 R000.0250;23039 R000.0251;23388 R000.0252;21720 R000.0253;22288 R000.0254;22297 R000.0255;22859 R000.0256;22371 R000.0257;23028 R000.0258;23039 R000.0259;23388 R000.0260;23558 R000.0261;23743 R000.0262;23751 R000.0263;23944 R000.0264;23815 R000.0265;23995 R000.0266;24004 R000.0267;24088 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (658801) 33554432, degreeTerms% "04584 1;04588 -1;16441 -1;16584 -1;17755 -1;17829 -1;17789 -1;17870 -1;21576 -1;21597 -1;22233 -2;22288 -2;22817 -2;22859 -2;22962 -2;23028 -2;23337 -2;23388 -2;23695 -1;23743 -1;23920 -1;23944 -1;23962 -1;23995 -1;24043 -1;24088 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04588 P003.0967;16441 R000.0269;16584 R000.0238;17755 R000.0270;17829 R000.0240;17789 R000.0271;17870 R000.0242;21576 R000.0272;21597 R000.0244;22233 R000.0273;22288 R000.0246;22817 R000.0274;22859 R000.0248;22962 R000.0275;23028 R000.0250;23337 R000.0276;23388 R000.0252;22233 R000.0277;22288 R000.0254;22817 R000.0278;22859 R000.0256;22962 R000.0279;23028 R000.0258;23337 R000.0280;23388 R000.0260;23695 R000.0281;23743 R000.0262;23920 R000.0282;23944 R000.0264;23962 R000.0283;23995 R000.0266;24043 R000.0284;24088 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-815565) 67108864, degreeTerms% "04584 1;04587 -1;16449 -1;16593 -1;17755 -1;17829 -1;17799 -1;17879 -1;21576 -1;21597 -1;22242 -2;22297 -2;22817 -2;22859 -2;22973 -2;23039 -2;23337 -2;23388 -2;23703 -1;23751 -1;23920 -1;23944 -1;23971 -1;24004 -1;24043 -1;24088 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04587 P003.0967;16449 R000.0285;16593 R000.0239;17755 R000.0270;17829 R000.0240;17799 R000.0286;17879 R000.0243;21576 R000.0272;21597 R000.0244;22242 R000.0287;22297 R000.0247;22817 R000.0274;22859 R000.0248;22973 R000.0288;23039 R000.0251;23337 R000.0276;23388 R000.0252;22242 R000.0289;22297 R000.0255;22817 R000.0278;22859 R000.0256;22973 R000.0290;23039 R000.0259;23337 R000.0280;23388 R000.0260;23703 R000.0291;23751 R000.0263;23920 R000.0282;23944 R000.0264;23971 R000.0292;24004 R000.0267;24043 R000.0284;24088 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2044001) 67108864, degreeTerms% "04584 1;04586 -1;16469 -1;16620 -1;17789 -1;17870 -1;17799 -1;17879 -1;21576 -1;21597 -1;22332 -2;22371 -2;22962 -2;23028 -2;22973 -2;23039 -2;23337 -2;23388 -2;23781 -1;23815 -1;23962 -1;23995 -1;23971 -1;24004 -1;24043 -1;24088 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04586 P003.0967;16469 R000.0293;16620 R000.0241;17789 R000.0271;17870 R000.0242;17799 R000.0286;17879 R000.0243;21576 R000.0272;21597 R000.0244;22332 R000.0294;22371 R000.0249;22962 R000.0275;23028 R000.0250;22973 R000.0288;23039 R000.0251;23337 R000.0276;23388 R000.0252;22332 R000.0295;22371 R000.0257;22962 R000.0279;23028 R000.0258;22973 R000.0290;23039 R000.0259;23337 R000.0280;23388 R000.0260;23781 R000.0296;23815 R000.0265;23962 R000.0283;23995 R000.0266;23971 R000.0292;24004 R000.0267;24043 R000.0284;24088 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (111081) 16777216, degreeTerms% "04584 1;04585 -1;21654 -1;21720 -1;22233 -1;22288 -1;22242 -1;22297 -1;22817 -1;22859 -1;22332 -1;22371 -1;22962 -1;23028 -1;22973 -1;23039 -1;23337 -1;23388 -1;23531 -1;23558 -1;23695 -1;23743 -1;23703 -1;23751 -1;23920 -1;23944 -1;23781 -1;23815 -1;23962 -1;23995 -1;23971 -1;24004 -1;24043 -1;24088 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04585 R000.0297;21654 R000.0298;21720 R000.0245;22233 R000.0273;22288 R000.0246;22242 R000.0287;22297 R000.0247;22817 R000.0274;22859 R000.0248;22332 R000.0294;22371 R000.0249;22962 R000.0275;23028 R000.0250;22973 R000.0288;23039 R000.0251;23337 R000.0276;23388 R000.0252;23531 R000.0299;23558 R000.0261;23695 R000.0281;23743 R000.0262;23703 R000.0291;23751 R000.0263;23920 R000.0282;23944 R000.0264;23781 R000.0296;23815 R000.0265;23962 R000.0283;23995 R000.0266;23971 R000.0292;24004 R000.0267;24043 R000.0284;24088 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (111081) 16777216, degreeTerms% "04584 1;04585 -1;21654 -1;21720 -1;22233 -1;22288 -1;22242 -1;22297 -1;22817 -1;22859 -1;22332 -1;22371 -1;22962 -1;23028 -1;22973 -1;23039 -1;23337 -1;23388 -1;23531 -1;23558 -1;23695 -1;23743 -1;23703 -1;23751 -1;23920 -1;23944 -1;23781 -1;23815 -1;23962 -1;23995 -1;23971 -1;24004 -1;24043 -1;24088 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (498071) 67108864, degreeTerms% "00660 1;00661 -1;02148 -1;02917 -1;02972 -1;03431 -1;03174 -1;03596 -1;03591 -1;03748 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00661 P001.0478;02148 P002.0833;02972 P002.0820;02917 P002.0829;03431 P002.0831;03174 P002.0781;03591 P002.0813;03596 P002.0832;03748 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (447951) 16777216, degreeTerms% "00660 1;00666 -1;01608 -1;02917 -1;01824 -1;03431 -1;02963 -1;03596 -1;03424 -1;03748 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00666 P001.0478;01608 P002.0830;01824 P002.0769;02963 P002.0821;03424 P002.0771;02917 P002.0829;03431 P002.0831;03596 P002.0832;03748 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2347303) 67108864, degreeTerms% "00660 1;00669 -1;01604 -1;02972 -1;01824 -1;03431 -1;02908 -1;03591 -1;03424 -1;03748 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00669 P003.1004;01604 P002.0776;01824 P002.0769;02908 P002.0817;03424 P002.0771;02972 P002.0820;03431 P002.0831;03591 P002.0813;03748 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1071279) 33554432, degreeTerms% "00660 1;00663 -1;02133 -1;03174 -1;02963 -1;03596 -1;02908 -1;03591 -1;03424 -1;03748 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00663 P001.0478;02133 P002.0780;02908 P002.0817;02963 P002.0821;03424 P002.0771;03174 P002.0781;03591 P002.0813;03596 P002.0832;03748 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (853431) 67108864, degreeTerms% "02143 1;02148 -1;04595 -1;06458 -1;06493 -1;08969 -1;06695 -1;09216 -1;09243 -1;12180 -1;12406 -1;12668 -1;12702 -1;13440 -1;12921 -1;13721 -1;13754 -1;14280 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02148 P003.0966;04595 P003.0967;06458 P003.0968;06493 P003.0969;08969 P003.0970;06695 P003.0971;09216 P003.0972;09243 P003.0973;12180 P003.0974;12406 P003.0975;12668 P003.0976;12702 P003.0977;13440 P003.0978;12921 P003.0979;13721 P003.0980;13754 P003.0981;14280 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2658535) 33554432, degreeTerms% "02143 1;02147 -1;05260 -1;06458 -1;07519 -1;08969 -1;08704 -1;09216 -1;12055 -1;12180 -1;09886 -1;12668 -1;11029 -1;13440 -1;13518 -1;13721 -1;14004 -1;14280 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02147 P003.0966;05260 P003.0983;06458 P003.0968;07519 P003.0984;08969 P003.0970;08704 P003.0985;09216 P003.0972;12055 P003.0986;12180 P003.0974;09886 P003.0987;12668 P003.0976;11029 P003.0988;13440 P003.0978;13518 P003.0989;13721 P003.0980;14004 P003.0990;14280 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-95793) 33554432, degreeTerms% "02143 1;02146 -1;05323 -1;06493 -1;07519 -1;08969 -1;08732 -1;09243 -1;12055 -1;12180 -1;09956 -1;12702 -1;11029 -1;13440 -1;13551 -1;13754 -1;14004 -1;14280 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02146 P003.0966;05323 P003.0991;06493 P003.0969;07519 P003.0984;08969 P003.0970;08732 P003.0992;09243 P003.0973;12055 P003.0986;12180 P003.0974;09956 P003.0993;12702 P003.0977;11029 P003.0988;13440 P003.0978;13551 P003.0994;13754 P003.0981;14004 P003.0990;14280 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1253479) 16777216, degreeTerms% "02143 1;02145 -1;05849 -1;06695 -1;08704 -1;09216 -1;08732 -1;09243 -1;12055 -1;12180 -1;12788 -1;12921 -1;13518 -1;13721 -1;13551 -1;13754 -1;14004 -1;14280 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02145 P003.0966;05849 R000.0302;06695 P003.0971;08704 P003.0985;09216 P003.0972;08732 P003.0992;09243 P003.0973;12055 P003.0986;12180 P003.0974;12788 P003.1005;12921 P003.0979;13518 P003.0989;13721 P003.0980;13551 P003.0994;13754 P003.0981;14004 P003.0990;14280 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4924977) 67108864, degreeTerms% "02143 1;02144 -1;08639 -1;12406 -1;09886 -1;12668 -1;09956 -1;12702 -1;11029 -1;13440 -1;12788 -1;12921 -1;13518 -1;13721 -1;13551 -1;13754 -1;14004 -1;14280 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02144 P003.0966;08639 P003.0997;12406 P003.0975;09886 P003.0987;12668 P003.0976;09956 P003.0993;12702 P003.0977;11029 P003.0988;13440 P003.0978;12788 P003.1005;12921 P003.0979;13518 P003.0989;13721 P003.0980;13551 P003.0994;13754 P003.0981;14004 P003.0990;14280 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1165771) 33554432, degreeTerms% "04590 1;04595 -1;16157 -1;16586 -1;16591 -1;17831 -1;16621 -1;17872 -1;17876 -1;21599 -1;21721 -2;22289 -2;22296 -2;22860 -2;22372 -2;23030 -2;23037 -2;23389 -2;23559 -1;23744 -1;23750 -1;23945 -1;23816 -1;23997 -1;24002 -1;24089 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04595 P003.0967;16157 R000.0237;16586 R000.0238;16591 R000.0239;17831 R000.0240;16621 R000.0241;17872 R000.0242;17876 R000.0243;21599 R000.0244;21721 R000.0245;22289 R000.0246;22296 R000.0247;22860 R000.0248;22372 R000.0249;23030 R000.0250;23037 R000.0251;23389 R000.0252;21721 R000.0253;22289 R000.0254;22296 R000.0255;22860 R000.0256;22372 R000.0257;23030 R000.0258;23037 R000.0259;23389 R000.0260;23559 R000.0261;23744 R000.0262;23750 R000.0263;23945 R000.0264;23816 R000.0265;23997 R000.0266;24002 R000.0267;24089 R000.0268"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (673177) 16777216, degreeTerms% "04590 1;04594 -1;16443 -1;16586 -1;17756 -1;17831 -1;17792 -1;17872 -1;21577 -1;21599 -1;22234 -2;22289 -2;22818 -2;22860 -2;22964 -2;23030 -2;23338 -2;23389 -2;23696 -1;23744 -1;23921 -1;23945 -1;23964 -1;23997 -1;24044 -1;24089 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04594 P003.0967;16443 R000.0269;16586 R000.0238;17756 R000.0270;17831 R000.0240;17792 R000.0271;17872 R000.0242;21577 R000.0272;21599 R000.0244;22234 R000.0273;22289 R000.0246;22818 R000.0274;22860 R000.0248;22964 R000.0275;23030 R000.0250;23338 R000.0276;23389 R000.0252;22234 R000.0277;22289 R000.0254;22818 R000.0278;22860 R000.0256;22964 R000.0279;23030 R000.0258;23338 R000.0280;23389 R000.0260;23696 R000.0281;23744 R000.0262;23921 R000.0282;23945 R000.0264;23964 R000.0283;23997 R000.0266;24044 R000.0284;24089 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (131517) 33554432, degreeTerms% "04590 1;04593 -1;16447 -1;16591 -1;17756 -1;17831 -1;17796 -1;17876 -1;21577 -1;21599 -1;22241 -2;22296 -2;22818 -2;22860 -2;22971 -2;23037 -2;23338 -2;23389 -2;23702 -1;23750 -1;23921 -1;23945 -1;23969 -1;24002 -1;24044 -1;24089 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04593 P003.0967;16447 R000.0285;16591 R000.0239;17756 R000.0270;17831 R000.0240;17796 R000.0286;17876 R000.0243;21577 R000.0272;21599 R000.0244;22241 R000.0287;22296 R000.0247;22818 R000.0274;22860 R000.0248;22971 R000.0288;23037 R000.0251;23338 R000.0276;23389 R000.0252;22241 R000.0289;22296 R000.0255;22818 R000.0278;22860 R000.0256;22971 R000.0290;23037 R000.0259;23338 R000.0280;23389 R000.0260;23702 R000.0291;23750 R000.0263;23921 R000.0282;23945 R000.0264;23969 R000.0292;24002 R000.0267;24044 R000.0284;24089 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1259621) 33554432, degreeTerms% "04590 1;04592 -1;16470 -1;16621 -1;17792 -1;17872 -1;17796 -1;17876 -1;21577 -1;21599 -1;22333 -2;22372 -2;22964 -2;23030 -2;22971 -2;23037 -2;23338 -2;23389 -2;23782 -1;23816 -1;23964 -1;23997 -1;23969 -1;24002 -1;24044 -1;24089 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04592 P003.0967;16470 R000.0293;16621 R000.0241;17792 R000.0271;17872 R000.0242;17796 R000.0286;17876 R000.0243;21577 R000.0272;21599 R000.0244;22333 R000.0294;22372 R000.0249;22964 R000.0275;23030 R000.0250;22971 R000.0288;23037 R000.0251;23338 R000.0276;23389 R000.0252;22333 R000.0295;22372 R000.0257;22964 R000.0279;23030 R000.0258;22971 R000.0290;23037 R000.0259;23338 R000.0280;23389 R000.0260;23782 R000.0296;23816 R000.0265;23964 R000.0283;23997 R000.0266;23969 R000.0292;24002 R000.0267;24044 R000.0284;24089 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-306485) 67108864, degreeTerms% "04590 1;04591 -1;21655 -1;21721 -1;22234 -1;22289 -1;22241 -1;22296 -1;22818 -1;22860 -1;22333 -1;22372 -1;22964 -1;23030 -1;22971 -1;23037 -1;23338 -1;23389 -1;23532 -1;23559 -1;23696 -1;23744 -1;23702 -1;23750 -1;23921 -1;23945 -1;23782 -1;23816 -1;23964 -1;23997 -1;23969 -1;24002 -1;24044 -1;24089 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04591 R000.0297;21655 R000.0298;21721 R000.0245;22234 R000.0273;22289 R000.0246;22241 R000.0287;22296 R000.0247;22818 R000.0274;22860 R000.0248;22333 R000.0294;22372 R000.0249;22964 R000.0275;23030 R000.0250;22971 R000.0288;23037 R000.0251;23338 R000.0276;23389 R000.0252;23532 R000.0299;23559 R000.0261;23696 R000.0281;23744 R000.0262;23702 R000.0291;23750 R000.0263;23921 R000.0282;23945 R000.0264;23782 R000.0296;23816 R000.0265;23964 R000.0283;23997 R000.0266;23969 R000.0292;24002 R000.0267;24044 R000.0284;24089 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-306485) 67108864, degreeTerms% "04590 1;04591 -1;21655 -1;21721 -1;22234 -1;22289 -1;22241 -1;22296 -1;22818 -1;22860 -1;22333 -1;22372 -1;22964 -1;23030 -1;22971 -1;23037 -1;23338 -1;23389 -1;23532 -1;23559 -1;23696 -1;23744 -1;23702 -1;23750 -1;23921 -1;23945 -1;23782 -1;23816 -1;23964 -1;23997 -1;23969 -1;24002 -1;24044 -1;24089 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (218907) 33554432, degreeTerms% "02160 1;02164 -1;04601 -1;06556 -2;09007 -1;06746 -1;09277 -2;12185 -1;12340 -1;12716 -2;13448 -1;12934 -1;13775 -2;14286 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02164 P003.0966;04601 P003.0967;06556 P003.0968;06556 P003.0969;09007 P003.0970;06746 P003.0971;09277 P003.0972;09277 P003.0973;12185 P003.0974;12340 P003.0975;12716 P003.0999;12716 P003.0977;13448 P003.1000;12934 P003.0979;13775 P003.0980;13775 P003.0981;14286 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (473505) 33554432, degreeTerms% "02160 1;02163 -1;05393 -1;06556 -1;07562 -1;09007 -1;08767 -1;09277 -1;12066 -1;12185 -1;10033 -1;12716 -1;11068 -1;13448 -1;13572 -1;13775 -1;14010 -1;14286 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02163 P003.1001;05393 P003.0983;06556 P003.0968;07562 P003.0984;09007 P003.0970;08767 P003.0985;09277 P003.0972;12066 P003.0986;12185 P003.0974;10033 P003.0987;12716 P003.0999;11068 P003.0988;13448 P003.1000;13572 P003.0989;13775 P003.0980;14010 P003.0990;14286 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (473505) 33554432, degreeTerms% "02160 1;02163 -1;05393 -1;06556 -1;07562 -1;09007 -1;08767 -1;09277 -1;12066 -1;12185 -1;10033 -1;12716 -1;11068 -1;13448 -1;13572 -1;13775 -1;14010 -1;14286 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2558737) 67108864, degreeTerms% "02160 1;02162 -1;05869 -1;06746 -1;08767 -2;09277 -2;12066 -1;12185 -1;12801 -1;12934 -1;13572 -2;13775 -2;14010 -1;14286 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02162 P003.0966;05869 P003.0995;06746 P003.0971;08767 P003.0985;09277 P003.0972;08767 P003.0992;09277 P003.0973;12066 P003.0986;12185 P003.0974;12801 P003.0996;12934 P003.0979;13572 P003.0989;13775 P003.0980;13572 P003.0994;13775 P003.0981;14010 P003.0990;14286 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (101215) 67108864, degreeTerms% "02160 1;02161 -1;08541 -1;12340 -1;10033 -2;12716 -2;11068 -1;13448 -1;12801 -1;12934 -1;13572 -2;13775 -2;14010 -1;14286 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02161 P003.0966;08541 P003.0997;12340 P003.0975;10033 P003.0987;12716 P003.0999;10033 P003.0993;12716 P003.0977;11068 P003.0988;13448 P003.1000;12801 P003.0996;12934 P003.0979;13572 P003.0989;13775 P003.0980;13572 P003.0994;13775 P003.0981;14010 P003.0990;14286 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (244573) 67108864, degreeTerms% "04596 1;04601 -1;16158 -1;16600 -2;17837 -1;16629 -1;17881 -2;21600 -1;21708 -1;22298 -2;22861 -1;22374 -1;23040 -2;23390 -1;21722 -1;22305 -2;22867 -1;22380 -1;23048 -2;23397 -1;23560 -1;23752 -2;23946 -1;23818 -1;24005 -2;24090 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04601 P003.0967;16158 R000.0237;16600 R000.0238;16600 R000.0239;17837 R000.0240;16629 R000.0241;17881 R000.0242;17881 R000.0243;21600 R000.0244;21708 R000.0245;22298 R000.0246;22298 R000.0247;22861 R000.0248;22374 R000.0249;23040 R000.0250;23040 R000.0251;23390 R000.0252;21722 R000.0253;22305 R000.0254;22305 R000.0255;22867 R000.0256;22380 R000.0257;23048 R000.0258;23048 R000.0259;23397 R000.0260;23560 R000.0261;23752 R000.0262;23752 R000.0263;23946 R000.0264;23818 R000.0265;24005 R000.0266;24005 R000.0267;24090 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-51659) 16777216, degreeTerms% "04596 1;04600 -1;16450 -1;16600 -1;17757 -1;17837 -1;17801 -1;17881 -1;21579 -1;21600 -1;22243 -1;22298 -1;22819 -1;22861 -1;22974 -1;23040 -1;23339 -1;23390 -1;22250 -1;22305 -1;22825 -1;22867 -1;22982 -1;23048 -1;23346 -1;23397 -1;23704 -1;23752 -1;23922 -1;23946 -1;23972 -1;24005 -1;24045 -1;24090 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04600 R000.0300;16450 R000.0269;16600 R000.0238;17757 R000.0270;17837 R000.0240;17801 R000.0271;17881 R000.0242;21579 R000.0272;21600 R000.0244;22243 R000.0273;22298 R000.0246;22819 R000.0274;22861 R000.0248;22974 R000.0275;23040 R000.0250;23339 R000.0276;23390 R000.0252;22250 R000.0277;22305 R000.0254;22825 R000.0278;22867 R000.0256;22982 R000.0279;23048 R000.0258;23346 R000.0280;23397 R000.0260;23704 R000.0281;23752 R000.0262;23922 R000.0282;23946 R000.0264;23972 R000.0283;24005 R000.0266;24045 R000.0284;24090 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-51659) 16777216, degreeTerms% "04596 1;04600 -1;16450 -1;16600 -1;17757 -1;17837 -1;17801 -1;17881 -1;21579 -1;21600 -1;22243 -1;22298 -1;22819 -1;22861 -1;22974 -1;23040 -1;23339 -1;23390 -1;22250 -1;22305 -1;22825 -1;22867 -1;22982 -1;23048 -1;23346 -1;23397 -1;23704 -1;23752 -1;23922 -1;23946 -1;23972 -1;24005 -1;24045 -1;24090 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2010789) 33554432, degreeTerms% "04596 1;04599 -1;16473 -1;16629 -1;17801 -2;17881 -2;21579 -1;21600 -1;22335 -1;22374 -1;22974 -2;23040 -2;23339 -1;23390 -1;22341 -1;22380 -1;22982 -2;23048 -2;23346 -1;23397 -1;23784 -1;23818 -1;23972 -2;24005 -2;24045 -1;24090 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04599 P003.0967;16473 R000.0293;16629 R000.0241;17801 R000.0271;17881 R000.0242;17801 R000.0286;17881 R000.0243;21579 R000.0272;21600 R000.0244;22335 R000.0294;22374 R000.0249;22974 R000.0275;23040 R000.0250;22974 R000.0288;23040 R000.0251;23339 R000.0276;23390 R000.0252;22341 R000.0295;22380 R000.0257;22982 R000.0279;23048 R000.0258;22982 R000.0290;23048 R000.0259;23346 R000.0280;23397 R000.0260;23784 R000.0296;23818 R000.0265;23972 R000.0283;24005 R000.0266;23972 R000.0292;24005 R000.0267;24045 R000.0284;24090 R000.0268"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-49123) 4194304, degreeTerms% "04596 1;04598 -1;21643 -1;21708 -1;22243 -2;22298 -2;22819 -1;22861 -1;22335 -1;22374 -1;22974 -2;23040 -2;23339 -1;23390 -1;23533 -1;23560 -1;23704 -2;23752 -2;23922 -1;23946 -1;23784 -1;23818 -1;23972 -2;24005 -2;24045 -1;24090 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04598 P003.0967;21643 R000.0298;21708 R000.0245;22243 R000.0273;22298 R000.0246;22243 R000.0287;22298 R000.0247;22819 R000.0274;22861 R000.0248;22335 R000.0294;22374 R000.0249;22974 R000.0275;23040 R000.0250;22974 R000.0288;23040 R000.0251;23339 R000.0276;23390 R000.0252;23533 R000.0299;23560 R000.0261;23704 R000.0281;23752 R000.0262;23704 R000.0291;23752 R000.0263;23922 R000.0282;23946 R000.0264;23784 R000.0296;23818 R000.0265;23972 R000.0283;24005 R000.0266;23972 R000.0292;24005 R000.0267;24045 R000.0284;24090 R000.0268"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (753259) 33554432, degreeTerms% "04596 1;04597 -1;21656 -1;21722 -1;22250 -2;22305 -2;22825 -1;22867 -1;22341 -1;22380 -1;22982 -2;23048 -2;23346 -1;23397 -1;23533 -1;23560 -1;23704 -2;23752 -2;23922 -1;23946 -1;23784 -1;23818 -1;23972 -2;24005 -2;24045 -1;24090 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04597 P003.0967;21656 R000.0301;21722 R000.0253;22250 R000.0277;22305 R000.0254;22250 R000.0289;22305 R000.0255;22825 R000.0278;22867 R000.0256;22341 R000.0295;22380 R000.0257;22982 R000.0279;23048 R000.0258;22982 R000.0290;23048 R000.0259;23346 R000.0280;23397 R000.0260;23533 R000.0299;23560 R000.0261;23704 R000.0281;23752 R000.0262;23704 R000.0291;23752 R000.0263;23922 R000.0282;23946 R000.0264;23784 R000.0296;23818 R000.0265;23972 R000.0283;24005 R000.0266;23972 R000.0292;24005 R000.0267;24045 R000.0284;24090 R000.0268"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.More.x4_635_5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-471933) 16777216, degreeTerms% "04602 1;04606 -1;16159 -1;16601 -2;17838 -1;16630 -1;17882 -2;21601 -1;21711 -2;22299 -4;22862 -2;22375 -2;23041 -4;23391 -2;23561 -1;23753 -2;23947 -1;23819 -1;24006 -2;24091 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04606 P003.0967;16159 R000.0237;16601 R000.0238;16601 R000.0239;17838 R000.0240;16630 R000.0241;17882 R000.0242;17882 R000.0243;21601 R000.0244;21711 R000.0245;22299 R000.0246;22299 R000.0247;22862 R000.0248;22375 R000.0249;23041 R000.0250;23041 R000.0251;23391 R000.0252;21711 R000.0253;22299 R000.0254;22299 R000.0255;22862 R000.0256;22375 R000.0257;23041 R000.0258;23041 R000.0259;23391 R000.0260;23561 R000.0261;23753 R000.0262;23753 R000.0263;23947 R000.0264;23819 R000.0265;24006 R000.0266;24006 R000.0267;24091 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (918949) 67108864, degreeTerms% "04602 1;04605 -1;16451 -1;16601 -1;17758 -1;17838 -1;17802 -1;17882 -1;21580 -1;21601 -1;22244 -2;22299 -2;22820 -2;22862 -2;22975 -2;23041 -2;23340 -2;23391 -2;23705 -1;23753 -1;23923 -1;23947 -1;23973 -1;24006 -1;24046 -1;24091 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04605 R000.0300;16451 R000.0269;16601 R000.0238;17758 R000.0270;17838 R000.0240;17802 R000.0271;17882 R000.0242;21580 R000.0272;21601 R000.0244;22244 R000.0273;22299 R000.0246;22820 R000.0274;22862 R000.0248;22975 R000.0275;23041 R000.0250;23340 R000.0276;23391 R000.0252;22244 R000.0277;22299 R000.0254;22820 R000.0278;22862 R000.0256;22975 R000.0279;23041 R000.0258;23340 R000.0280;23391 R000.0260;23705 R000.0281;23753 R000.0262;23923 R000.0282;23947 R000.0264;23973 R000.0283;24006 R000.0266;24046 R000.0284;24091 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (918949) 67108864, degreeTerms% "04602 1;04605 -1;16451 -1;16601 -1;17758 -1;17838 -1;17802 -1;17882 -1;21580 -1;21601 -1;22244 -2;22299 -2;22820 -2;22862 -2;22975 -2;23041 -2;23340 -2;23391 -2;23705 -1;23753 -1;23923 -1;23947 -1;23973 -1;24006 -1;24046 -1;24091 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03568
end
