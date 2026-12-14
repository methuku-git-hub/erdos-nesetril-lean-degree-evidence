module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R001
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691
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
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.Keys.P014
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2121491) 67108864, degreeTerms% "04921 1;04924 -1;16238 -1;16885 -2;18379 -1;21769 -1;21865 -2;22504 -1;18105 -2;18851 -2;21883 -2;22510 -2;25753 -2;25808 -2;26437 -2;26475 -2;25657 -1;25814 -2;26479 -1;27330 -1;27368 -2;27391 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04924 R002.0658;16238 R002.0659;16885 R001.0628;16885 R002.0660;18379 R001.0629;21769 R002.0661;21865 R001.0632;21865 R002.0662;22504 R001.0633;18105 R002.0663;18851 R001.0636;21883 R002.0664;22510 R001.0637;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;18105 R002.0667;21883 R002.0644;18851 R002.0668;22510 R002.0645;25753 R002.0669;26437 R002.0648;25808 R002.0670;26475 R002.0649;25657 R002.0671;25814 R002.0652;25814 R002.0672;26479 R002.0653;27330 R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5024739) 67108864, degreeTerms% "04921 1;04923 -1;17927 -1;18089 -2;18845 -1;21769 -1;21865 -2;22504 -1;25627 -2;25654 -2;25746 -2;25801 -2;25753 -2;25808 -2;26437 -2;26475 -2;27299 -1;27328 -2;27364 -1;27330 -1;27368 -2;27391 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04923 R002.0658;17927 R002.0675;18089 R001.0630;18089 R002.0676;18845 R001.0631;21769 R002.0661;21865 R001.0632;21865 R002.0662;22504 R001.0633;25627 R002.0677;25654 R001.0638;25746 R002.0678;25801 R001.0639;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;25627 R002.0679;25746 R002.0646;25654 R002.0680;25801 R002.0647;25753 R002.0669;26437 R002.0648;25808 R002.0670;26475 R002.0649;27299 R002.0681;27328 R002.0654;27328 R002.0682;27364 R002.0655;27330 R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3419831) 33554432, degreeTerms% "04921 1;04922 -1;17932 -1;18095 -1;21774 -1;21871 -1;18105 -1;18851 -1;21883 -1;22510 -1;25627 -1;25654 -1;25746 -1;25801 -1;25753 -1;25808 -1;26437 -1;26475 -1;25630 -1;25759 -2;26441 -1;25657 -1;25814 -2;26479 -1;27299 -1;27328 -2;27364 -1;27330 -1;27368 -2;27391 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04922 R001.0625;17932 R002.0683;18095 R001.0634;21774 R002.0684;21871 R001.0635;18105 R002.0663;18851 R001.0636;21883 R002.0664;22510 R001.0637;25627 R002.0677;25654 R001.0638;25746 R002.0678;25801 R001.0639;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;25630 R002.0685;25759 R002.0650;25759 R002.0686;26441 R002.0651;25657 R002.0671;25814 R002.0652;25814 R002.0672;26479 R002.0653;27299 R002.0681;27328 R002.0654;27328 R002.0682;27364 R002.0655;27330 R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3419831) 33554432, degreeTerms% "04921 1;04922 -1;17932 -1;21774 -1;18095 -1;21871 -1;18105 -1;21883 -1;18851 -1;22510 -1;25627 -1;25746 -1;25654 -1;25801 -1;25753 -1;26437 -1;25808 -1;26475 -1;25630 -1;25759 -2;26441 -1;25657 -1;25814 -2;26479 -1;27299 -1;27328 -2;27364 -1;27330 -1;27368 -2;27391 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04922 R001.0625;17932 R002.0683;18095 R001.0634;21774 R002.0684;21871 R001.0635;18105 R002.0663;18851 R001.0636;21883 R002.0664;22510 R001.0637;25627 R002.0677;25654 R001.0638;25746 R002.0678;25801 R001.0639;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;25630 R002.0685;25759 R002.0650;25759 R002.0686;26441 R002.0651;25657 R002.0671;25814 R002.0652;25814 R002.0672;26479 R002.0653;27299 R002.0681;27328 R002.0654;27328 R002.0682;27364 R002.0655;27330 R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00408 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2377721) 67108864, degreeTerms% "00408 1;00417 -1;00951 -1;01629 -2;02367 -1;02426 -1;02935 -2;03470 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00417 P001.0481;00951 P001.0523;01629 P002.0684;01629 R002.0691;02367 R002.0692;02426 P001.0577;02935 P001.0528;02935 P001.0570;03470 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00408 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-352485) 33554432, degreeTerms% "00408 1;00410 -1;01251 -1;01629 -1;02159 -1;02367 -1;02631 -1;02935 -1;03224 -1;03470 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00410 P001.0571;01251 P001.0572;01629 P002.0684;02159 P001.0532;02367 R002.0692;02631 P001.0573;02935 P001.0528;03224 P001.0534;03470 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-352485) 33554432, degreeTerms% "00408 1;00410 -1;01251 -1;01629 -1;02159 -1;02367 -1;02631 -1;02935 -1;03224 -1;03470 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00408 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2299351) 33554432, degreeTerms% "00408 1;00409 -1;01838 -1;02426 -1;02631 -2;02935 -2;03224 -1;03470 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00409 P001.0481;01838 P001.0537;02426 P001.0577;02631 P001.0573;02935 P001.0528;02631 P001.0536;02935 P001.0570;03224 P001.0534;03470 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-80143) 8388608, degreeTerms% "01244 1;01256 -1;04027 -1;05343 -1;04311 -1;05951 -1;05618 -1;08421 -1;06552 -1;09005 -1;06164 -1;08869 -1;06615 -1;09078 -1;09667 -1;10687 -1;10248 -1;10920 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01256 P002.0680;04027 P002.0652;04311 R001.0623;05343 P002.0654;05951 R001.0624;05618 P002.0656;06552 P002.0657;08421 P002.0658;09005 P002.0659;06164 P002.0660;06615 P002.0661;08869 P002.0662;09078 P002.0663;09667 P002.0664;10248 P002.0665;10687 P002.0666;10920 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-512695) 16777216, degreeTerms% "01244 1;01247 -1;04929 -1;05343 -1;05392 -1;05951 -1;08277 -1;08421 -1;08764 -1;09005 -1;08316 -1;08869 -1;08468 -1;09078 -1;10402 -1;10687 -1;10722 -1;10920 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01247 P002.0680;04929 P002.0668;05343 P002.0654;05392 P002.0669;05951 R001.0624;08277 P002.0670;08421 P002.0658;08764 P002.0671;09005 P002.0659;08316 P002.0672;08869 P002.0662;08468 P002.0673;09078 P002.0663;10402 P002.0674;10687 P002.0666;10722 P002.0675;10920 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1679181) 67108864, degreeTerms% "01244 1;01251 -1;04065 -1;04311 -1;05392 -1;05951 -1;06139 -1;06552 -1;08764 -1;09005 -1;05646 -1;06615 -1;08468 -1;09078 -1;09707 -1;10248 -1;10722 -1;10920 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01251 P002.0680;04065 P002.0681;04311 R001.0623;05392 P002.0669;05951 R001.0624;06139 P002.0677;06552 P002.0657;08764 P002.0671;09005 P002.0659;05646 P002.0682;06615 P002.0661;08468 P002.0673;09078 P002.0663;09707 P002.0679;10248 P002.0665;10722 P002.0675;10920 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1134609) 33554432, degreeTerms% "01244 1;01246 -1;05146 -1;05618 -1;08277 -1;08421 -1;06139 -1;06552 -1;08764 -1;09005 -1;09535 -1;09667 -1;10402 -1;10687 -1;09707 -1;10248 -1;10722 -1;10920 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01246 P002.0680;05146 P002.0676;05618 P002.0656;06139 P002.0677;06552 P002.0657;08277 P002.0670;08421 P002.0658;08764 P002.0671;09005 P002.0659;09535 P002.0678;09667 P002.0664;09707 P002.0679;10248 P002.0665;10402 P002.0674;10687 P002.0666;10722 P002.0675;10920 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3634931) 67108864, degreeTerms% "01244 1;01245 -1;05174 -1;06164 -1;08316 -1;08869 -1;05646 -1;06615 -1;08468 -1;09078 -1;09535 -1;09667 -1;10402 -1;10687 -1;09707 -1;10248 -1;10722 -1;10920 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01245 P002.0680;05174 P002.0683;06164 P002.0660;05646 P002.0682;06615 P002.0661;08316 P002.0672;08869 P002.0662;08468 P002.0673;09078 P002.0663;09535 P002.0678;09667 P002.0664;09707 P002.0679;10248 P002.0665;10402 P002.0674;10687 P002.0666;10722 P002.0675;10920 P002.0667"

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
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-39529) 2097152, degreeTerms% "04926 1;04930 -1;16236 -1;16892 -2;18384 -1;18104 -2;18854 -2;21882 -2;22514 -2;25655 -1;25810 -2;26476 -1;21781 -1;21900 -2;22520 -1;25780 -2;25835 -2;26457 -2;26495 -2;27329 -1;27370 -2;27392 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04930 R002.0687;16236 R001.0626;16892 R001.0627;16892 R001.0628;18384 R001.0629;18104 R001.0630;18854 R001.0631;21882 R001.0632;22514 R001.0633;18104 R001.0634;21882 R001.0635;18854 R001.0636;22514 R001.0637;25655 R001.0638;25810 R001.0639;25810 R002.0640;26476 R002.0641;21781 R002.0642;21900 R002.0643;21900 R002.0644;22520 R002.0645;25780 R002.0646;25835 R002.0647;26457 R002.0648;26495 R002.0649;25780 R002.0650;26457 R002.0651;25835 R002.0652;26495 R002.0653;27329 R002.0654;27370 R002.0655;27370 R002.0656;27392 R002.0657"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-591427) 16777216, degreeTerms% "04926 1;04929 -1;16242 -1;16892 -1;16895 -1;18384 -1;18113 -1;18854 -1;21893 -2;22514 -2;21777 -1;21882 -1;25755 -1;25810 -1;26438 -1;26476 -1;18116 -1;21900 -1;18857 -1;22520 -1;25666 -1;25835 -1;25837 -2;26495 -2;25782 -1;26457 -1;27334 -1;27370 -1;27373 -1;27392 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04929 R002.0687;16242 R002.0688;16892 R001.0627;16895 R002.0660;18384 R001.0629;18113 R002.0676;18854 R001.0631;21893 R002.0662;22514 R001.0633;21777 R002.0684;21882 R001.0635;21893 R002.0664;22514 R001.0637;25755 R002.0678;25810 R001.0639;26438 R002.0666;26476 R002.0641;18116 R002.0689;21900 R002.0643;18857 R002.0668;22520 R002.0645;25666 R002.0680;25835 R002.0647;25837 R002.0670;26495 R002.0649;25782 R002.0686;26457 R002.0651;25837 R002.0672;26495 R002.0653;27334 R002.0682;27370 R002.0655;27373 R002.0674;27392 R002.0657"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-591427) 16777216, degreeTerms% "04926 1;04929 -1;16242 -1;16892 -1;16895 -1;18384 -1;21777 -1;21882 -1;21893 -2;22514 -2;18113 -1;18854 -1;25755 -1;25810 -1;26438 -1;26476 -1;18116 -1;21900 -1;18857 -1;22520 -1;25782 -1;26457 -1;25837 -2;26495 -2;25666 -1;25835 -1;27334 -1;27370 -1;27373 -1;27392 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04929 R002.0687;16242 R002.0688;16892 R001.0627;16895 R002.0660;18384 R001.0629;18113 R002.0676;18854 R001.0631;21893 R002.0662;22514 R001.0633;21777 R002.0684;21882 R001.0635;21893 R002.0664;22514 R001.0637;25755 R002.0678;25810 R001.0639;26438 R002.0666;26476 R002.0641;18116 R002.0689;21900 R002.0643;18857 R002.0668;22520 R002.0645;25666 R002.0680;25835 R002.0647;25837 R002.0670;26495 R002.0649;25782 R002.0686;26457 R002.0651;25837 R002.0672;26495 R002.0653;27334 R002.0682;27370 R002.0655;27373 R002.0674;27392 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (716293) 33554432, degreeTerms% "04926 1;04928 -1;17935 -1;18104 -1;18113 -1;18854 -1;21777 -1;21882 -1;21893 -1;22514 -1;25628 -1;25655 -1;25755 -2;25810 -2;26438 -1;26476 -1;25639 -1;25780 -1;25666 -1;25835 -1;25782 -1;26457 -1;25837 -1;26495 -1;27300 -1;27329 -1;27334 -2;27370 -2;27373 -1;27392 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04928 R002.0687;17935 R002.0675;18104 R001.0630;18113 R002.0676;18854 R001.0631;21777 R002.0661;21882 R001.0632;21893 R002.0662;22514 R001.0633;25628 R002.0677;25655 R001.0638;25755 R002.0678;25810 R001.0639;25755 R002.0665;25810 R002.0640;26438 R002.0666;26476 R002.0641;25639 R002.0679;25780 R002.0646;25666 R002.0680;25835 R002.0647;25782 R002.0669;26457 R002.0648;25837 R002.0670;26495 R002.0649;27300 R002.0681;27329 R002.0654;27334 R002.0682;27370 R002.0655;27334 R002.0673;27370 R002.0656;27373 R002.0674;27392 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (716293) 33554432, degreeTerms% "04926 1;04928 -1;17935 -1;18104 -1;21777 -1;21882 -1;18113 -1;18854 -1;21893 -1;22514 -1;25628 -1;25655 -1;25755 -2;25810 -2;26438 -1;26476 -1;25639 -1;25780 -1;25782 -1;26457 -1;25666 -1;25835 -1;25837 -1;26495 -1;27300 -1;27329 -1;27334 -2;27370 -2;27373 -1;27392 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04928 R002.0687;17935 R002.0675;18104 R001.0630;18113 R002.0676;18854 R001.0631;21777 R002.0661;21882 R001.0632;21893 R002.0662;22514 R001.0633;25628 R002.0677;25655 R001.0638;25755 R002.0678;25810 R001.0639;25755 R002.0665;25810 R002.0640;26438 R002.0666;26476 R002.0641;25639 R002.0679;25780 R002.0646;25666 R002.0680;25835 R002.0647;25782 R002.0669;26457 R002.0648;25837 R002.0670;26495 R002.0649;27300 R002.0681;27329 R002.0654;27334 R002.0682;27370 R002.0655;27334 R002.0673;27370 R002.0656;27373 R002.0674;27392 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-560163) 16777216, degreeTerms% "04926 1;04927 -1;17939 -1;21781 -1;18116 -2;21900 -2;18857 -1;22520 -1;25639 -2;25780 -2;25666 -2;25835 -2;25782 -2;26457 -2;25837 -2;26495 -2;27300 -1;27329 -1;27334 -2;27370 -2;27373 -1;27392 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04927 R002.0687;17939 R002.0690;21781 R002.0642;18116 R002.0689;21900 R002.0643;18116 R002.0667;21900 R002.0644;18857 R002.0668;22520 R002.0645;25639 R002.0679;25780 R002.0646;25666 R002.0680;25835 R002.0647;25782 R002.0669;26457 R002.0648;25837 R002.0670;26495 R002.0649;25639 R002.0685;25780 R002.0650;25782 R002.0686;26457 R002.0651;25666 R002.0671;25835 R002.0652;25837 R002.0672;26495 R002.0653;27300 R002.0681;27329 R002.0654;27334 R002.0682;27370 R002.0655;27334 R002.0673;27370 R002.0656;27373 R002.0674;27392 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (60387) 67108864, degreeTerms% "01263 1;01269 -1;04047 -1;04316 -1;05357 -1;05956 -1;05625 -1;06566 -2;08434 -1;09024 -2;06145 -1;08785 -1;09679 -1;10260 -1;10701 -1;10926 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01269 P002.0651;04047 P002.0652;04316 R001.0623;05357 P002.0654;05956 R001.0624;05625 P002.0656;06566 P002.0657;08434 P002.0658;09024 P002.0659;06145 P002.0660;06566 P002.0661;08785 P002.0662;09024 P002.0663;09679 P002.0664;10260 P002.0665;10701 P002.0666;10926 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (60387) 67108864, degreeTerms% "01263 1;01269 -1;04047 -1;04316 -1;05357 -1;05956 -1;06145 -1;06566 -2;08785 -1;09024 -2;05625 -1;08434 -1;09679 -1;10260 -1;10701 -1;10926 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01269 P002.0651;04047 P002.0652;04316 R001.0623;05357 P002.0654;05956 R001.0624;05625 P002.0656;06566 P002.0657;08434 P002.0658;09024 P002.0659;06145 P002.0660;06566 P002.0661;08785 P002.0662;09024 P002.0663;09679 P002.0664;10260 P002.0665;10701 P002.0666;10926 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-10333443) 67108864, degreeTerms% "01263 1;01265 -1;04934 -1;05357 -2;05956 -1;08287 -2;08434 -2;08785 -2;09024 -2;10408 -1;10701 -2;10926 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01265 P002.0651;04934 P002.0668;05357 P002.0654;05357 P002.0669;05956 R001.0624;08287 P002.0670;08434 P002.0658;08785 P002.0671;09024 P002.0659;08287 P002.0672;08785 P002.0662;08434 P002.0673;09024 P002.0663;10408 P002.0674;10701 P002.0666;10701 P002.0675;10926 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-240265) 4194304, degreeTerms% "01263 1;01264 -1;05153 -1;05625 -1;06145 -1;06566 -1;08287 -1;08434 -1;08785 -1;09024 -1;09549 -1;09679 -2;10260 -1;10408 -1;10701 -2;10926 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01264 P002.0651;05153 P002.0676;05625 P002.0656;06145 P002.0677;06566 P002.0657;08287 P002.0670;08434 P002.0658;08785 P002.0671;09024 P002.0659;09549 P002.0678;09679 P002.0664;09679 P002.0679;10260 P002.0665;10408 P002.0674;10701 P002.0666;10701 P002.0675;10926 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-240265) 4194304, degreeTerms% "01263 1;01264 -1;05153 -1;06145 -1;05625 -1;06566 -1;08287 -1;08785 -1;08434 -1;09024 -1;09549 -1;09679 -2;10260 -1;10408 -1;10701 -2;10926 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01264 P002.0651;05153 P002.0676;05625 P002.0656;06145 P002.0677;06566 P002.0657;08287 P002.0670;08434 P002.0658;08785 P002.0671;09024 P002.0659;09549 P002.0678;09679 P002.0664;09679 P002.0679;10260 P002.0665;10408 P002.0674;10701 P002.0666;10701 P002.0675;10926 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2066235) 67108864, degreeTerms% "04931 1;04935 -1;16239 -1;16893 -1;16894 -1;18385 -1;18106 -1;18855 -1;21884 -1;22515 -1;18107 -1;21886 -2;18856 -1;22517 -2;25658 -1;25815 -2;25816 -1;26480 -2;21779 -1;21895 -1;25760 -1;26442 -1;25781 -1;26458 -1;25836 -1;26496 -1;27331 -1;27371 -1;27372 -1;27393 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04935 R001.0625;16239 R001.0626;16893 R001.0627;16894 R001.0628;18385 R001.0629;18106 R001.0630;18855 R001.0631;21884 R001.0632;22515 R001.0633;18107 R001.0634;21886 R001.0635;18856 R001.0636;22517 R001.0637;25658 R001.0638;25815 R001.0639;25816 R002.0640;26480 R002.0641;21779 R002.0642;21886 R002.0643;21895 R002.0644;22517 R002.0645;25760 R002.0646;25815 R002.0647;26442 R002.0648;26480 R002.0649;25781 R002.0650;26458 R002.0651;25836 R002.0652;26496 R002.0653;27331 R002.0654;27371 R002.0655;27372 R002.0656;27393 R002.0657"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2066235) 67108864, degreeTerms% "04931 1;04935 -1;16239 -1;16893 -1;16894 -1;18385 -1;18106 -1;18855 -1;21884 -1;22515 -1;21779 -1;21886 -2;21895 -1;22517 -2;25760 -1;25815 -2;26442 -1;26480 -2;18107 -1;18856 -1;25658 -1;25816 -1;25781 -1;26458 -1;25836 -1;26496 -1;27331 -1;27371 -1;27372 -1;27393 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04935 R001.0625;16239 R001.0626;16893 R001.0627;16894 R001.0628;18385 R001.0629;18106 R001.0630;18855 R001.0631;21884 R001.0632;22515 R001.0633;18107 R001.0634;21886 R001.0635;18856 R001.0636;22517 R001.0637;25658 R001.0638;25815 R001.0639;25816 R002.0640;26480 R002.0641;21779 R002.0642;21886 R002.0643;21895 R002.0644;22517 R002.0645;25760 R002.0646;25815 R002.0647;26442 R002.0648;26480 R002.0649;25781 R002.0650;26458 R002.0651;25836 R002.0652;26496 R002.0653;27331 R002.0654;27371 R002.0655;27372 R002.0656;27393 R002.0657"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1627985) 67108864, degreeTerms% "04931 1;04934 -1;16243 -1;16894 -2;18385 -1;21778 -1;21884 -2;22515 -1;18114 -2;18856 -2;21895 -2;22517 -2;25761 -2;25816 -2;26442 -2;26480 -2;25667 -1;25836 -2;26496 -1;27335 -1;27372 -2;27393 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04934 R002.0658;16243 R002.0659;16894 R001.0628;16894 R002.0660;18385 R001.0629;21778 R002.0661;21884 R001.0632;21884 R002.0662;22515 R001.0633;18114 R002.0663;18856 R001.0636;21895 R002.0664;22517 R001.0637;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;18114 R002.0667;21895 R002.0644;18856 R002.0668;22517 R002.0645;25761 R002.0669;26442 R002.0648;25816 R002.0670;26480 R002.0649;25667 R002.0671;25836 R002.0652;25836 R002.0672;26496 R002.0653;27335 R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2288605) 16777216, degreeTerms% "04931 1;04933 -1;17936 -1;18106 -2;18855 -1;21778 -1;21884 -2;22515 -1;25631 -2;25658 -2;25760 -2;25815 -2;25761 -2;25816 -2;26442 -2;26480 -2;27301 -1;27331 -2;27371 -1;27335 -1;27372 -2;27393 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04933 R002.0658;17936 R002.0675;18106 R001.0630;18106 R002.0676;18855 R001.0631;21778 R002.0661;21884 R001.0632;21884 R002.0662;22515 R001.0633;25631 R002.0677;25658 R001.0638;25760 R002.0678;25815 R001.0639;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;25631 R002.0679;25760 R002.0646;25658 R002.0680;25815 R002.0647;25761 R002.0669;26442 R002.0648;25816 R002.0670;26480 R002.0649;27301 R002.0681;27331 R002.0654;27331 R002.0682;27371 R002.0655;27335 R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6256483) 67108864, degreeTerms% "04931 1;04932 -1;17937 -1;18107 -1;21779 -1;21886 -1;18114 -1;18856 -1;21895 -1;22517 -1;25631 -1;25658 -1;25760 -1;25815 -1;25761 -1;25816 -1;26442 -1;26480 -1;25640 -1;25781 -2;26458 -1;25667 -1;25836 -2;26496 -1;27301 -1;27331 -2;27371 -1;27335 -1;27372 -2;27393 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04932 R001.0625;17937 R002.0683;18107 R001.0634;21779 R002.0684;21886 R001.0635;18114 R002.0663;18856 R001.0636;21895 R002.0664;22517 R001.0637;25631 R002.0677;25658 R001.0638;25760 R002.0678;25815 R001.0639;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;25640 R002.0685;25781 R002.0650;25781 R002.0686;26458 R002.0651;25667 R002.0671;25836 R002.0652;25836 R002.0672;26496 R002.0653;27301 R002.0681;27331 R002.0654;27331 R002.0682;27371 R002.0655;27335 R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6256483) 67108864, degreeTerms% "04931 1;04932 -1;17937 -1;21779 -1;18107 -1;21886 -1;18114 -1;21895 -1;18856 -1;22517 -1;25631 -1;25760 -1;25658 -1;25815 -1;25761 -1;26442 -1;25816 -1;26480 -1;25640 -1;25781 -2;26458 -1;25667 -1;25836 -2;26496 -1;27301 -1;27331 -2;27371 -1;27335 -1;27372 -2;27393 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04932 R001.0625;17937 R002.0683;18107 R001.0634;21779 R002.0684;21886 R001.0635;18114 R002.0663;18856 R001.0636;21895 R002.0664;22517 R001.0637;25631 R002.0677;25658 R001.0638;25760 R002.0678;25815 R001.0639;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;25640 R002.0685;25781 R002.0650;25781 R002.0686;26458 R002.0651;25667 R002.0671;25836 R002.0652;25836 R002.0672;26496 R002.0653;27301 R002.0681;27331 R002.0654;27331 R002.0682;27371 R002.0655;27335 R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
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

end EN.Certificate.ReplayDegreeRows.Rows04496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1258231) 16777216, degreeTerms% "00018 1;00022 -1;00168 -1;00475 -1;00280 -1;00580 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00022 P001.0442;00168 P001.0444;00280 P001.0445;00475 P001.0446;00580 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-670729) 33554432, degreeTerms% "00018 1;00019 -1;00226 -1;00475 -1;00403 -1;00580 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00019 P001.0442;00226 P001.0450;00403 P001.0472;00475 P001.0446;00580 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, degreeTerms% "00018 1;00032 -1;00120 -1;00280 -1;00403 -1;00580 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00032 P001.0442;00120 P001.0471;00280 P001.0445;00403 P001.0472;00580 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-207611) 16777216, degreeTerms% "00220 1;00221 -1;01014 -1;02523 -1;01420 -1;02776 -1;01961 -1;02724 -1;02243 -1;03059 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00221 P001.0464;01014 P001.0474;01961 P001.0456;01420 P001.0466;02243 P001.0457;02523 P001.0467;02724 P001.0458;02776 P001.0517;03059 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3022607) 67108864, degreeTerms% "00220 1;00223 -1;01084 -1;02523 -1;01905 -1;02776 -1;01380 -1;02724 -1;02153 -1;03059 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00223 P001.0464;01084 P001.0460;01380 P001.0454;01905 P002.0640;02153 P001.0455;02523 P001.0467;02724 P001.0458;02776 P001.0517;03059 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1458871) 67108864, degreeTerms% "00220 1;00229 -1;00865 -1;01420 -1;01905 -1;02776 -1;01242 -1;02243 -1;02153 -1;03059 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00229 P001.0464;00865 P002.0641;01242 P001.0453;01905 P002.0640;02153 P001.0455;01420 P001.0466;02243 P001.0457;02776 P001.0517;03059 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (4389713) 67108864, degreeTerms% "00220 1;00239 -1;00810 -1;01961 -1;01380 -1;02724 -1;01242 -1;02243 -1;02153 -1;03059 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00239 P001.0464;00810 P001.0452;01242 P001.0453;01380 P001.0454;02153 P001.0455;01961 P001.0456;02243 P001.0457;02724 P001.0458;03059 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1641083) 33554432, degreeTerms% "01074 1;01075 -1;04942 -1;05469 -1;07076 -1;08334 -1;06028 -1;06364 -1;08645 -1;08903 -1;09494 -1;09603 -1;09793 -1;10046 -1;09575 -1;09733 -1;10010 -1;10205 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01075 P001.0608;04942 P002.0644;06028 P001.0617;05469 P001.0629;06364 P001.0618;07076 P001.0635;08645 P001.0619;08334 R001.0461;08903 P001.0620;09494 P002.0643;09575 P001.0621;09603 P002.0642;09733 P001.0622;09793 P002.0647;10010 P001.0623;10046 P001.0632;10205 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (703675) 67108864, degreeTerms% "01074 1;01084 -1;03963 -1;05469 -1;05194 -1;08334 -1;04246 -1;06364 -1;05865 -1;08903 -1;06000 -1;09603 -1;08571 -1;10046 -1;06299 -1;09733 -1;08762 -1;10205 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01084 P001.0608;03963 P001.0625;04246 P001.0610;05194 P001.0626;05865 P001.0612;06000 P001.0627;06299 P001.0614;08571 P001.0628;08762 P001.0616;05469 P001.0629;06364 P001.0618;08334 R001.0461;08903 P001.0620;09603 P002.0642;09733 P001.0622;10046 P001.0632;10205 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-40871) 4194304, degreeTerms% "01074 1;01080 -1;04741 -1;07076 -1;05194 -1;08334 -1;05144 -1;08645 -1;05865 -1;08903 -1;07093 -1;09793 -1;08571 -1;10046 -1;08275 -1;10010 -1;08762 -1;10205 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01080 P001.0608;04741 P001.0633;05144 P001.0611;05194 P001.0626;05865 P001.0612;07093 P001.0634;08275 P001.0615;08571 P001.0628;08762 P001.0616;07076 P001.0635;08645 P001.0619;08334 R001.0461;08903 P001.0620;09793 P002.0647;10010 P001.0623;10046 P001.0632;10205 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2517397) 33554432, degreeTerms% "01074 1;01089 -1;03924 -1;06028 -1;04246 -1;06364 -1;05144 -1;08645 -1;05865 -1;08903 -1;05450 -1;09575 -1;06299 -1;09733 -1;08275 -1;10010 -1;08762 -1;10205 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01089 P001.0608;03924 P001.0609;04246 P001.0610;05144 P001.0611;05865 P001.0612;05450 P002.0646;06299 P001.0614;08275 P001.0615;08762 P001.0616;06028 P001.0617;06364 P001.0618;08645 P001.0619;08903 P001.0620;09575 P001.0621;09733 P001.0622;10010 P001.0623;10205 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-910531) 67108864, degreeTerms% "01074 1;01077 -1;04969 -1;09494 -1;06000 -1;09603 -1;07093 -1;09793 -1;08571 -1;10046 -1;05450 -1;09575 -1;06299 -1;09733 -1;08275 -1;10010 -1;08762 -1;10205 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01077 P001.0608;04969 P001.0637;05450 P002.0646;06000 P001.0627;06299 P001.0614;07093 P001.0634;08275 P001.0615;08571 P001.0628;08762 P001.0616;09494 P002.0643;09575 P001.0621;09603 P002.0642;09733 P001.0622;09793 P002.0647;10010 P001.0623;10046 P001.0632;10205 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1650895) 16777216, degreeTerms% "00017 1;00031 -1;00119 -1;00279 -1;00399 -1;00579 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00031 P001.0442;00119 P001.0448;00279 P001.0445;00399 P001.0449;00579 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1477135) 67108864, degreeTerms% "00017 1;00021 -1;00167 -1;00279 -1;00474 -1;00579 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00021 P001.0442;00167 P001.0444;00279 P001.0445;00474 P001.0446;00579 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2215083) 33554432, degreeTerms% "00017 1;00018 -1;00216 -1;00399 -1;00474 -1;00579 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00018 P001.0442;00216 P001.0450;00399 P001.0449;00474 P001.0446;00579 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-64847) 33554432, degreeTerms% "00162 1;00168 -1;00753 -1;01282 -1;01108 -1;02031 -1;01833 -1;02626 -1;02029 -1;03022 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00168 P001.0464;00753 P001.0465;01108 P001.0453;01833 P001.0461;02029 P001.0455;01282 P001.0466;02031 P001.0457;02626 P001.0463;03022 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4350741) 67108864, degreeTerms% "00162 1;00163 -1;01007 -1;01282 -1;01835 -1;02031 -1;02514 -1;02626 -1;02621 -1;03022 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00163 P001.0464;01007 P001.0468;01835 P001.0607;01282 P001.0466;02031 P001.0457;02514 P001.0462;02621 P001.0458;02626 P001.0463;03022 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (157275) 33554432, degreeTerms% "00162 1;00170 -1;00750 -1;01108 -1;01835 -1;02031 -1;01273 -1;02029 -1;02621 -1;03022 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00170 P001.0451;00750 P001.0484;01108 P001.0453;01273 P001.0454;02029 P001.0455;01835 P001.0607;02031 P001.0457;02621 P001.0458;03022 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6311) 33554432, degreeTerms% "00162 1;00165 -1;00998 -1;01833 -1;02514 -1;02626 -1;01273 -1;02029 -1;02621 -1;03022 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00165 P001.0451;00998 P001.0460;01273 P001.0454;01833 P001.0461;02029 P001.0455;02514 P001.0462;02621 P001.0458;02626 P001.0463;03022 P001.0459"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1269025) 16777216, degreeTerms% "01000 1;01014 -1;03899 -1;05414 -1;04211 -1;06259 -1;05068 -1;08231 -1;05823 -1;08714 -1;06052 -1;09537 -1;06383 -1;09708 -1;08617 -1;09983 -1;08888 -1;10180 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01014 P001.0608;03899 P001.0609;04211 P001.0610;05068 P001.0611;05823 P001.0612;05414 P001.0613;06259 P001.0614;08231 P001.0615;08714 P001.0616;06052 P001.0617;06383 P001.0618;08617 P001.0619;08888 P001.0620;09537 P001.0621;09708 P001.0622;09983 P001.0623;10180 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2954093) 33554432, degreeTerms% "01000 1;01002 -1;04941 -1;05414 -1;05971 -1;06259 -1;07015 -1;08231 -1;08540 -1;08714 -1;09495 -1;09537 -1;09601 -1;09708 -1;09763 -1;09983 -1;10031 -1;10180 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01002 P001.0608;04941 P001.0637;05414 P001.0613;05971 R002.0693;06259 P001.0614;07015 P001.0634;08231 P001.0615;08540 P001.0628;08714 P001.0616;09495 P005.1611;09537 P001.0621;09601 P001.0631;09708 P001.0622;09763 P001.0636;09983 P001.0623;10031 P001.0632;10180 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2192265) 67108864, degreeTerms% "01000 1;01009 -1;03950 -1;04211 -1;05971 -1;06259 -1;05172 -1;05823 -1;08540 -1;08714 -1;05479 -1;06383 -1;09601 -1;09708 -1;08314 -1;08888 -1;10031 -1;10180 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01009 P001.0608;03950 R002.0694;04211 P001.0610;05172 P001.0626;05823 P001.0612;05971 R002.0693;06259 P001.0614;08540 P001.0628;08714 P001.0616;05479 P001.0629;06383 P001.0618;08314 P001.0630;08888 P001.0620;09601 P001.0631;09708 P001.0622;10031 P001.0632;10180 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2758771) 33554432, degreeTerms% "01000 1;01005 -1;04697 -1;05068 -1;07015 -1;08231 -1;05172 -1;05823 -1;08540 -1;08714 -1;07040 -1;08617 -1;09763 -1;09983 -1;08314 -1;08888 -1;10031 -1;10180 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01005 P001.0608;04697 P001.0633;05068 P001.0611;05172 P001.0626;05823 P001.0612;07015 P001.0634;08231 P001.0615;08540 P001.0628;08714 P001.0616;07040 P001.0635;08617 P001.0619;08314 P001.0630;08888 P001.0620;09763 P001.0636;09983 P001.0623;10031 P001.0632;10180 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (11037) 8388608, degreeTerms% "01000 1;01001 -1;04987 -1;06052 -1;09495 -1;09537 -1;05479 -1;06383 -1;09601 -1;09708 -1;07040 -1;08617 -1;09763 -1;09983 -1;08314 -1;08888 -1;10031 -1;10180 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01001 P001.0608;04987 P001.0639;06052 P001.0617;05479 P001.0629;06383 P001.0618;07040 P001.0635;08617 P001.0619;08314 P001.0630;08888 P001.0620;09495 P005.1611;09537 P001.0621;09601 P001.0631;09708 P001.0622;09763 P001.0636;09983 P001.0623;10031 P001.0632;10180 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1326945) 67108864, degreeTerms% "04936 1;04942 -1;16244 -1;16896 -1;17014 -1;18439 -1;17991 -1;18452 -1;21903 -1;22531 -1;18200 -1;22153 -1;19025 -1;22718 -1;25620 -1;25747 -1;25991 -1;26552 -1;22039 -1;22166 -1;24690 -1;25768 -1;22665 -1;22739 -1;26536 -1;26591 -1;27403 -1;27435 -1;27495 -1;27595 -1;27549 -1;27604 -1;27675 -1;27717 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04942 R002.0695;16244 R002.0696;16896 R002.0697;17014 R002.0698;18439 R002.0699;17991 R002.0700;18452 R002.0701;21903 R002.0702;22531 R002.0703;18200 R002.0704;22153 R002.0705;19025 R002.0706;22718 R002.0707;25620 R002.0708;25747 R002.0709;25991 R002.0710;26552 R002.0711;22039 R002.0712;22166 R002.0713;24690 R002.0714;25768 R002.0715;22665 R002.0716;22739 R002.0717;26536 R002.0718;26591 R002.0719;27403 R002.0720;27435 R002.0721;27495 R002.0722;27595 R002.0723;27549 R002.0724;27604 R002.0725;27675 R002.0726;27717 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-650737) 67108864, degreeTerms% "04936 1;04941 -1;16254 -1;16896 -1;18009 -1;18439 -1;17025 -1;18452 -1;21916 -1;22531 -1;22028 -1;22153 -1;22654 -1;22718 -1;24696 -1;25747 -1;26497 -1;26552 -1;18210 -1;22166 -1;25632 -1;25768 -1;19043 -1;22739 -1;26021 -1;26591 -1;27415 -1;27435 -1;27540 -1;27595 -1;27504 -1;27604 -1;27684 -1;27717 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04941 R002.0695;16254 R002.0728;16896 R002.0697;18009 R002.0729;18439 R002.0699;17025 R002.0730;18452 R002.0701;21916 R002.0731;22531 R002.0703;22028 R002.0732;22153 R002.0705;22654 R002.0733;22718 R002.0707;24696 R002.0734;25747 R002.0709;26497 R002.0735;26552 R002.0711;18210 R002.0736;22166 R002.0713;25632 R002.0737;25768 R002.0715;19043 R002.0738;22739 R002.0717;26021 R002.0739;26591 R002.0719;27415 R002.0740;27435 R002.0721;27540 R002.0741;27595 R002.0723;27504 R002.0742;27604 R002.0725;27684 R002.0743;27717 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6007465) 67108864, degreeTerms% "04936 1;04940 -1;16688 -1;17014 -1;18009 -1;18439 -1;21785 -1;21903 -1;21916 -1;22531 -1;18920 -1;19025 -1;22654 -1;22718 -1;25958 -1;25991 -1;26497 -1;26552 -1;24476 -1;24690 -1;25632 -1;25768 -1;25973 -1;26536 -1;26021 -1;26591 -1;27461 -1;27495 -1;27540 -1;27595 -1;27626 -1;27675 -1;27684 -1;27717 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04940 R002.0695;16688 R002.0744;17014 R002.0698;18009 R002.0729;18439 R002.0699;21785 R002.0745;21903 R002.0702;21916 R002.0731;22531 R002.0703;18920 R002.0746;19025 R002.0706;22654 R002.0733;22718 R002.0707;25958 R002.0747;25991 R002.0710;26497 R002.0735;26552 R002.0711;24476 R002.0748;24690 R002.0714;25632 R002.0737;25768 R002.0715;25973 R002.0749;26536 R002.0718;26021 R002.0739;26591 R002.0719;27461 R002.0750;27495 R002.0722;27540 R002.0741;27595 R002.0723;27626 R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3727593) 67108864, degreeTerms% "04936 1;04939 -1;16673 -1;17991 -1;17025 -1;18452 -1;21785 -1;21903 -1;21916 -1;22531 -1;24462 -1;25620 -1;24696 -1;25747 -1;25958 -1;25991 -1;26497 -1;26552 -1;18929 -1;22665 -1;19043 -1;22739 -1;25973 -1;26536 -1;26021 -1;26591 -1;27449 -1;27549 -1;27504 -1;27604 -1;27626 -1;27675 -1;27684 -1;27717 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04939 R002.0695;16673 R002.0752;17991 R002.0700;17025 R002.0730;18452 R002.0701;21785 R002.0745;21903 R002.0702;21916 R002.0731;22531 R002.0703;24462 R002.0753;25620 R002.0708;24696 R002.0734;25747 R002.0709;25958 R002.0747;25991 R002.0710;26497 R002.0735;26552 R002.0711;18929 R002.0754;22665 R002.0716;19043 R002.0738;22739 R002.0717;25973 R002.0749;26536 R002.0718;26021 R002.0739;26591 R002.0719;27449 R002.0755;27549 R002.0724;27504 R002.0742;27604 R002.0725;27626 R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-429503) 67108864, degreeTerms% "04936 1;04938 -1;17963 -1;18200 -1;22028 -1;22153 -1;18920 -1;19025 -1;22654 -1;22718 -1;24462 -1;25620 -1;24696 -1;25747 -1;25958 -1;25991 -1;26497 -1;26552 -1;27394 -1;27403 -1;27415 -1;27435 -1;27461 -1;27495 -1;27540 -1;27595 -1;27449 -1;27549 -1;27504 -1;27604 -1;27626 -1;27675 -1;27684 -1;27717 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04938 R002.0695;17963 R002.0756;18200 R002.0704;22028 R002.0732;22153 R002.0705;18920 R002.0746;19025 R002.0706;22654 R002.0733;22718 R002.0707;24462 R002.0753;25620 R002.0708;24696 R002.0734;25747 R002.0709;25958 R002.0747;25991 R002.0710;26497 R002.0735;26552 R002.0711;27394 R002.0757;27403 R002.0720;27415 R002.0740;27435 R002.0721;27461 R002.0750;27495 R002.0722;27540 R002.0741;27595 R002.0723;27449 R002.0755;27549 R002.0724;27504 R002.0742;27604 R002.0725;27626 R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-750417) 33554432, degreeTerms% "04936 1;04937 -1;17973 -1;22039 -1;18210 -1;22166 -1;24476 -1;24690 -1;25632 -1;25768 -1;18929 -1;22665 -1;19043 -1;22739 -1;25973 -1;26536 -1;26021 -1;26591 -1;27394 -1;27403 -1;27415 -1;27435 -1;27461 -1;27495 -1;27540 -1;27595 -1;27449 -1;27549 -1;27504 -1;27604 -1;27626 -1;27675 -1;27684 -1;27717 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04937 R002.0695;17973 R002.0758;22039 R002.0712;18210 R002.0736;22166 R002.0713;24476 R002.0748;24690 R002.0714;25632 R002.0737;25768 R002.0715;18929 R002.0754;22665 R002.0716;19043 R002.0738;22739 R002.0717;25973 R002.0749;26536 R002.0718;26021 R002.0739;26591 R002.0719;27394 R002.0757;27403 R002.0720;27415 R002.0740;27435 R002.0721;27461 R002.0750;27495 R002.0722;27540 R002.0741;27595 R002.0723;27449 R002.0755;27549 R002.0724;27504 R002.0742;27604 R002.0725;27626 R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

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

end EN.Certificate.ReplayDegreeRows.Rows04528
end
