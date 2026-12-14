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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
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
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import ENReplay.Keys.P017
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-192175) 8388608, degreeTerms% "01892 1;01893 -1;06061 -1;07274 -1;12326 -1;12388 -1;09559 -2;09931 -2;12565 -2;12695 -2;12817 -1;13126 -1;12982 -1;13341 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01893 P002.0921;06061 P002.0951;12326 P002.0955;07274 P002.0942;12388 P002.0931;09559 P002.0949;12565 P002.0932;09931 P002.0943;12695 P002.0933;09559 P002.0952;12565 P002.0934;09931 P002.0944;12695 P002.0935;12817 P002.0950;12982 P002.0936;13126 P002.0945;13341 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-48155) 67108864, degreeTerms% "00972 1;00982 -1;03866 -1;04884 -1;04193 -2;05769 -2;04680 -1;06937 -1;04891 -1;07381 -1;05791 -2;08017 -2;06961 -1;08219 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00982 P001.0523;03866 P001.0538;04193 P001.0539;04193 P001.0540;04680 P001.0541;04884 P001.0578;05769 P001.0543;05769 P001.0574;06937 P001.0545;04891 P001.0546;05791 P001.0547;05791 P001.0575;06961 P001.0549;07381 P001.0550;08017 P001.0551;08017 P001.0552;08219 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-570049) 16777216, degreeTerms% "00972 1;00974 -1;04780 -1;04884 -1;05570 -2;05769 -2;06737 -1;06937 -1;07271 -1;07381 -1;07817 -2;08017 -2;08129 -1;08219 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00974 P001.0523;04780 P001.0567;04884 P001.0578;05570 P001.0556;05769 P001.0543;05570 P001.0563;05769 P001.0574;06737 P001.0557;06937 P001.0545;07271 P001.0568;07381 P001.0550;07817 P001.0560;08017 P001.0551;07817 P001.0565;08017 P001.0552;08129 P001.0561;08219 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (126165) 8388608, degreeTerms% "00972 1;00977 -1;04038 -1;04193 -1;05570 -1;05769 -1;04609 -1;04680 -1;06737 -1;06937 -1;05631 -1;05791 -1;07817 -1;08017 -1;06761 -1;06961 -1;08129 -1;08219 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00977 P001.0576;04038 P001.0554;04193 P001.0539;04609 P001.0555;04680 P001.0541;05570 P001.0556;05769 P001.0543;06737 P001.0557;06937 P001.0545;05631 P001.0558;05791 P001.0547;06761 P001.0559;06961 P001.0549;07817 P001.0560;08017 P001.0551;08129 P001.0561;08219 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (126165) 8388608, degreeTerms% "00972 1;00977 -1;04038 -1;04193 -1;05570 -1;05769 -1;04609 -1;04680 -1;06737 -1;06937 -1;05631 -1;05791 -1;07817 -1;08017 -1;06761 -1;06961 -1;08129 -1;08219 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-632703) 16777216, degreeTerms% "00972 1;00973 -1;04829 -1;04891 -1;07271 -1;07381 -1;05631 -2;05791 -2;07817 -2;08017 -2;06761 -1;06961 -1;08129 -1;08219 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00973 P001.0523;04829 P001.0579;04891 P001.0546;05631 P001.0558;05791 P001.0547;05631 P001.0564;05791 P001.0575;06761 P001.0559;06961 P001.0549;07271 P001.0568;07381 P001.0550;07817 P001.0560;08017 P001.0551;07817 P001.0565;08017 P001.0552;08129 P001.0561;08219 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (175495) 16777216, degreeTerms% "04776 1;04781 -1;16190 -1;16750 -1;16800 -2;18163 -2;21671 -1;21996 -1;16826 -1;21718 -1;18319 -2;22294 -2;22418 -1;24380 -1;24135 -1;24182 -1;24528 -2;24819 -2;25100 -1;25346 -1;24583 -1;25215 -1;24956 -2;25414 -2;25472 -1;25574 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04781 R001.0465;16190 R001.0466;16750 R001.0467;16800 R001.0468;18163 R001.0469;16800 R001.0470;18163 R001.0471;21671 R001.0472;21996 R001.0473;16826 R001.0474;21718 R001.0475;18319 R001.0476;22294 R001.0477;18319 R001.0478;22294 R001.0479;22418 R001.0480;24380 R001.0481;24135 R001.0529;24182 R001.0483;24528 R001.0484;24819 R001.0485;24528 R001.0486;24819 R001.0487;25100 R001.0488;25346 R001.0489;24583 R001.0490;25215 R001.0491;24956 R001.0492;25414 R001.0493;24956 R001.0494;25414 R001.0495;25472 R001.0496;25574 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-125543) 16777216, degreeTerms% "04776 1;04780 -1;16402 -1;16750 -1;18026 -2;18163 -2;21933 -1;21996 -1;21694 -1;21718 -1;22194 -2;22294 -2;24332 -1;24380 -1;22085 -1;24182 -1;24764 -2;24819 -2;25317 -1;25346 -1;25169 -1;25215 -1;25378 -2;25414 -2;25516 -1;25574 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04780 R001.0465;16402 R001.0498;16750 R001.0467;18026 R001.0499;18163 R001.0469;18026 R001.0500;18163 R001.0471;21933 R001.0501;21996 R001.0473;21694 R001.0502;21718 R001.0475;22194 R001.0503;22294 R001.0477;22194 R001.0504;22294 R001.0479;24332 R001.0505;24380 R001.0481;22085 R001.0506;24182 R001.0483;24764 R001.0507;24819 R001.0485;24764 R001.0508;24819 R001.0487;25317 R001.0509;25346 R001.0489;25169 R001.0510;25215 R001.0491;25378 R001.0511;25414 R001.0493;25378 R001.0512;25414 R001.0495;25516 R001.0513;25574 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-340333) 33554432, degreeTerms% "04776 1;04779 -1;16704 -1;16800 -1;18026 -1;18163 -1;21647 -1;21671 -1;21933 -1;21996 -1;18228 -1;18319 -1;22194 -1;22294 -1;22340 -1;22418 -1;24332 -1;24380 -1;24492 -1;24528 -1;24764 -1;24819 -1;25061 -1;25100 -1;25317 -1;25346 -1;24901 -1;24956 -1;25378 -1;25414 -1;25443 -1;25472 -1;25516 -1;25574 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04779 R001.0514;16704 R001.0515;16800 R001.0468;18026 R001.0499;18163 R001.0469;21647 R001.0516;21671 R001.0472;21933 R001.0501;21996 R001.0473;18228 R001.0517;18319 R001.0476;22194 R001.0503;22294 R001.0477;22340 R001.0518;22418 R001.0480;24332 R001.0505;24380 R001.0481;24492 R001.0519;24528 R001.0484;24764 R001.0507;24819 R001.0485;25061 R001.0520;25100 R001.0488;25317 R001.0509;25346 R001.0489;24901 R001.0521;24956 R001.0492;25378 R001.0511;25414 R001.0493;25443 R001.0522;25472 R001.0496;25516 R001.0513;25574 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-340333) 33554432, degreeTerms% "04776 1;04779 -1;16704 -1;16800 -1;18026 -1;18163 -1;21647 -1;21671 -1;21933 -1;21996 -1;18228 -1;18319 -1;22194 -1;22294 -1;22340 -1;22418 -1;24332 -1;24380 -1;24492 -1;24528 -1;24764 -1;24819 -1;25061 -1;25100 -1;25317 -1;25346 -1;24901 -1;24956 -1;25378 -1;25414 -1;25443 -1;25472 -1;25516 -1;25574 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-123649) 16777216, degreeTerms% "04776 1;04778 -1;16733 -1;16826 -1;21694 -1;21718 -1;18228 -2;18319 -2;22194 -2;22294 -2;22340 -1;22418 -1;24332 -1;24380 -1;24554 -1;24583 -1;25169 -1;25215 -1;24901 -2;24956 -2;25378 -2;25414 -2;25443 -1;25472 -1;25516 -1;25574 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04778 R001.0465;16733 R001.0523;16826 R001.0474;21694 R001.0502;21718 R001.0475;18228 R001.0517;18319 R001.0476;22194 R001.0503;22294 R001.0477;18228 R001.0524;18319 R001.0478;22194 R001.0504;22294 R001.0479;22340 R001.0518;22418 R001.0480;24332 R001.0505;24380 R001.0481;24554 R001.0525;24583 R001.0490;25169 R001.0510;25215 R001.0491;24901 R001.0521;24956 R001.0492;25378 R001.0511;25414 R001.0493;24901 R001.0526;24956 R001.0494;25378 R001.0512;25414 R001.0495;25443 R001.0522;25472 R001.0496;25516 R001.0513;25574 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (406799) 67108864, degreeTerms% "04776 1;04777 -1;21757 -1;24135 -1;22085 -1;24182 -1;24492 -2;24528 -2;24764 -2;24819 -2;25061 -1;25100 -1;25317 -1;25346 -1;24554 -1;24583 -1;25169 -1;25215 -1;24901 -2;24956 -2;25378 -2;25414 -2;25443 -1;25472 -1;25516 -1;25574 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04777 R001.0465;21757 R001.0527;24135 R001.0529;22085 R001.0506;24182 R001.0483;24492 R001.0519;24528 R001.0484;24764 R001.0507;24819 R001.0485;24492 R001.0528;24528 R001.0486;24764 R001.0508;24819 R001.0487;25061 R001.0520;25100 R001.0488;25317 R001.0509;25346 R001.0489;24554 R001.0525;24583 R001.0490;25169 R001.0510;25215 R001.0491;24901 R001.0521;24956 R001.0492;25378 R001.0511;25414 R001.0493;24901 R001.0526;24956 R001.0494;25378 R001.0512;25414 R001.0495;25443 R001.0522;25472 R001.0496;25516 R001.0513;25574 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1521411) 33554432, degreeTerms% "00078 1;00081 -1;00299 -1;00534 -1;00605 -1;00687 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00081 P001.0443;00299 P001.0477;00534 P001.0478;00605 P001.0479;00687 P001.0480"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1966985) 67108864, degreeTerms% "00078 1;00087 -1;00285 -1;00534 -1;00582 -1;00687 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00087 P001.0443;00285 P001.0481;00534 P001.0478;00582 P001.0482;00687 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-339331) 8388608, degreeTerms% "00078 1;00079 -1;00453 -1;00605 -1;00582 -1;00687 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00079 P001.0443;00453 P001.0483;00582 P001.0482;00605 P001.0479;00687 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1805095) 67108864, degreeTerms% "00290 1;00300 -1;00888 -1;02433 -1;01458 -1;02802 -1;01536 -1;02940 -1;02288 -1;03351 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00300 P001.0481;00888 P001.0566;01458 P001.0524;01536 P001.0525;02288 P001.0526;02433 P003.0965;02802 P001.0528;02940 P001.0529;03351 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows04096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-516033) 33554432, degreeTerms% "00290 1;00291 -1;01973 -1;02433 -1;02562 -1;02802 -1;02734 -1;02940 -1;03105 -1;03351 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00291 P001.0481;01973 P001.0537;02433 P003.0965;02562 P001.0533;02802 P001.0528;02734 P001.0536;02940 P001.0529;03105 P001.0534;03351 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1826859) 67108864, degreeTerms% "00290 1;00296 -1;01116 -1;01458 -1;02562 -1;02802 -1;02044 -1;02288 -1;03105 -1;03351 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00296 P001.0481;01116 P001.0531;01458 P001.0524;02044 P001.0532;02288 P001.0526;02562 P001.0533;02802 P001.0528;03105 P001.0534;03351 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1156215) 67108864, degreeTerms% "00290 1;00293 -1;01178 -1;01536 -1;02734 -1;02940 -1;02044 -1;02288 -1;03105 -1;03351 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00293 P001.0481;01178 P001.0535;01536 P001.0525;02044 P001.0532;02288 P001.0526;02734 P001.0536;02940 P001.0529;03105 P001.0534;03351 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1158715) 67108864, degreeTerms% "01964 1;01968 -1;04788 -1;06167 -1;07102 -1;08808 -1;07161 -1;08871 -1;11986 -1;12106 -1;07220 -1;12340 -1;09805 -1;12592 -1;09952 -1;12716 -1;13061 -1;13367 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01968 P002.0921;04788 P002.0938;06167 P002.0923;07102 P002.0939;08808 P002.0925;07161 P002.0940;08871 P002.0927;11986 P002.0941;12106 P002.0929;07220 P002.0942;12340 P002.0931;09805 P002.0943;12592 P002.0933;09952 P002.0944;12716 P002.0935;13061 P002.0945;13367 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-239479) 8388608, degreeTerms% "01964 1;01973 -1;04542 -1;06167 -1;06337 -1;08808 -1;06400 -1;08871 -1;09157 -1;12106 -1;12291 -1;12340 -1;12520 -1;12592 -1;12572 -1;12716 -1;13008 -1;13367 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01973 P002.0921;04542 P002.0922;06167 P002.0923;06337 P002.0924;08808 P002.0925;06400 P002.0926;08871 P002.0927;09157 P002.0928;12106 P002.0929;12291 P002.0955;12340 P002.0931;12520 P003.0963;12592 P002.0933;12572 P002.0934;12716 P002.0935;13008 P002.0936;13367 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-579975) 67108864, degreeTerms% "01964 1;01967 -1;05070 -1;07102 -1;06337 -1;08808 -1;08619 -1;11986 -1;09157 -1;12106 -1;09512 -1;09805 -1;12520 -1;12592 -1;12752 -1;13061 -1;13008 -1;13367 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01967 P002.0921;05070 P002.0947;06337 P002.0924;07102 P002.0939;08808 P002.0925;08619 P002.0948;09157 P002.0928;11986 P002.0941;12106 P002.0929;09512 P003.0960;12520 P003.0963;09805 P002.0943;12592 P002.0933;12752 P002.0950;13008 P002.0936;13061 P002.0945;13367 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-348333) 16777216, degreeTerms% "01964 1;01966 -1;05210 -1;07161 -1;06400 -1;08871 -1;08619 -1;11986 -1;09157 -1;12106 -1;09580 -1;09952 -1;12572 -1;12716 -1;12752 -1;13061 -1;13008 -1;13367 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01966 P002.0921;05210 P002.0956;06400 P002.0926;07161 P002.0940;08871 P002.0927;08619 P002.0948;09157 P002.0928;11986 P002.0941;12106 P002.0929;09580 P002.0952;12572 P002.0934;09952 P002.0944;12716 P002.0935;12752 P002.0950;13008 P002.0936;13061 P002.0945;13367 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2020753) 33554432, degreeTerms% "01964 1;01965 -1;06029 -1;07220 -1;12291 -1;12340 -1;09512 -1;09805 -1;12520 -1;12592 -1;09580 -1;09952 -1;12572 -1;12716 -1;12752 -1;13061 -1;13008 -1;13367 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01965 P002.0921;06029 P002.0951;12291 P002.0955;07220 P002.0942;12340 P002.0931;09512 P003.0960;12520 P003.0963;09805 P002.0943;12592 P002.0933;09580 P002.0952;12572 P002.0934;09952 P002.0944;12716 P002.0935;12752 P002.0950;13008 P002.0936;13061 P002.0945;13367 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-523879) 16777216, degreeTerms% "00289 1;00299 -1;00887 -1;01457 -1;01535 -1;02287 -1;02431 -1;02800 -1;02939 -1;03350 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00299 P001.0481;00887 P001.0523;01457 P001.0524;01535 P001.0525;02287 P001.0526;02431 P001.0527;02800 P001.0528;02939 P001.0529;03350 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (143) 524288, degreeTerms% "00289 1;00295 -1;01114 -1;01457 -1;02043 -1;02287 -1;02559 -1;02800 -1;03104 -1;03350 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00295 P001.0481;01114 P001.0531;01457 P001.0524;02043 P001.0532;02287 P001.0526;02559 P001.0533;02800 P001.0528;03104 P001.0534;03350 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (92789) 16777216, degreeTerms% "00289 1;00292 -1;01177 -1;01535 -1;02043 -1;02287 -1;02732 -1;02939 -1;03104 -1;03350 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00292 P001.0481;01177 P001.0535;01535 P001.0525;02043 P001.0532;02287 P001.0526;02732 P001.0536;02939 P001.0529;03104 P001.0534;03350 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2071) 2097152, degreeTerms% "00289 1;00290 -1;01964 -1;02431 -1;02559 -1;02800 -1;02732 -1;02939 -1;03104 -1;03350 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00290 P001.0481;01964 P001.0537;02431 P001.0527;02559 P001.0533;02800 P001.0528;02732 P001.0536;02939 P001.0529;03104 P001.0534;03350 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (342413) 67108864, degreeTerms% "00877 1;00888 -1;03835 -1;04855 -1;04128 -1;05689 -1;04151 -1;05742 -1;04643 -1;06857 -1;04853 -1;07326 -1;05687 -1;07912 -1;05741 -1;07950 -1;06856 -1;08158 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00888 P001.0523;03835 P004.1448;04128 P001.0539;04151 P001.0540;04643 P001.0541;04853 P001.0542;05687 P001.0543;05741 P001.0544;06856 P001.0545;04855 R001.0533;05689 P001.0547;05742 P001.0548;06857 P001.0549;07326 P001.0550;07912 P001.0551;07950 P001.0552;08158 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-298203) 67108864, degreeTerms% "00877 1;00878 -1;04787 -1;04855 -1;05493 -1;05689 -1;05584 -1;05742 -1;06657 -1;06857 -1;07216 -1;07326 -1;07712 -1;07912 -1;07750 -1;07950 -1;08068 -1;08158 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00878 P001.0523;04787 P001.0579;04855 R001.0533;05493 P001.0558;05689 P001.0547;05584 P001.0564;05742 P001.0548;06657 P001.0559;06857 P001.0549;07216 P001.0568;07326 P001.0550;07712 P001.0560;07912 P001.0551;07750 P001.0565;07950 P001.0552;08068 P001.0561;08158 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-188837) 16777216, degreeTerms% "00877 1;00884 -1;03968 -1;04128 -1;05493 -1;05689 -1;04561 -1;04643 -1;06657 -1;06857 -1;05491 -1;05687 -1;07712 -1;07912 -1;06656 -1;06856 -1;08068 -1;08158 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00884 P001.0523;03968 P001.0554;04128 P001.0539;04561 P001.0555;04643 P001.0541;05491 P001.0556;05687 P001.0543;06656 P001.0557;06856 P001.0545;05493 P001.0558;05689 P001.0547;06657 P001.0559;06857 P001.0549;07712 P001.0560;07912 P001.0551;08068 P001.0561;08158 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (400433) 67108864, degreeTerms% "00877 1;00881 -1;03999 -1;04151 -1;05584 -1;05742 -1;04561 -1;04643 -1;06657 -1;06857 -1;05582 -1;05741 -1;07750 -1;07950 -1;06656 -1;06856 -1;08068 -1;08158 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00881 P001.0523;03999 P001.0562;04151 P001.0540;04561 P001.0555;04643 P001.0541;05582 P001.0563;05741 P001.0544;06656 P001.0557;06856 P001.0545;05584 P001.0564;05742 P001.0548;06657 P001.0559;06857 P001.0549;07750 P001.0565;07950 P001.0552;08068 P001.0561;08158 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (7667) 67108864, degreeTerms% "00877 1;00879 -1;04783 -1;04853 -1;07216 -1;07326 -1;05491 -1;05687 -1;07712 -1;07912 -1;05582 -1;05741 -1;07750 -1;07950 -1;06656 -1;06856 -1;08068 -1;08158 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00879 P001.0523;04783 P001.0567;04853 P001.0542;05491 P001.0556;05687 P001.0543;05582 P001.0563;05741 P001.0544;06656 P001.0557;06856 P001.0545;07216 P001.0568;07326 P001.0550;07712 P001.0560;07912 P001.0551;07750 P001.0565;07950 P001.0552;08068 P001.0561;08158 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-49035) 4194304, degreeTerms% "04782 1;04788 -1;16191 -1;16751 -1;16791 -1;18164 -1;16802 -1;18179 -1;21672 -1;22004 -1;16815 -1;21708 -1;18298 -1;22271 -1;18322 -1;22298 -1;22404 -1;24381 -1;24139 -1;24201 -1;24516 -1;24820 -1;24530 -1;24828 -1;25101 -1;25347 -1;24570 -1;25201 -1;24941 -1;25398 -1;24958 -1;25416 -1;25457 -1;25575 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04788 R001.0465;16191 R001.0466;16751 R001.0467;16791 R001.0468;18164 R001.0469;16802 R001.0470;18179 R001.0471;21672 R001.0472;22004 R001.0473;16815 R001.0474;21708 R001.0475;18298 R001.0476;22271 R001.0477;18322 R001.0478;22298 R001.0479;22404 R001.0480;24381 R001.0481;24139 R001.0529;24201 R001.0483;24516 R001.0484;24820 R001.0485;24530 R001.0530;24828 R001.0487;25101 R001.0488;25347 R001.0489;24570 R001.0490;25201 R001.0491;24941 R001.0492;25398 R001.0493;24958 R001.0494;25416 R001.0495;25457 R001.0496;25575 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (130897) 67108864, degreeTerms% "04782 1;04787 -1;16408 -1;16751 -1;18027 -1;18164 -1;18034 -1;18179 -1;21934 -1;22004 -1;21685 -1;21708 -1;22181 -1;22271 -1;22198 -1;22298 -1;24333 -1;24381 -1;22104 -1;24201 -1;24765 -1;24820 -1;24773 -1;24828 -1;25318 -1;25347 -1;25155 -1;25201 -1;25362 -1;25398 -1;25380 -1;25416 -1;25517 -1;25575 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04787 R001.0465;16408 R001.0498;16751 R001.0467;18027 R001.0499;18164 R001.0469;18034 R001.0500;18179 R001.0471;21934 R001.0501;22004 R001.0473;21685 R001.0502;21708 R001.0475;22181 R001.0503;22271 R001.0477;22198 R001.0504;22298 R001.0479;24333 R001.0505;24381 R001.0481;22104 R001.0506;24201 R001.0483;24765 R001.0507;24820 R001.0485;24773 R001.0508;24828 R001.0487;25318 R001.0509;25347 R001.0489;25155 R001.0510;25201 R001.0491;25362 R001.0511;25398 R001.0493;25380 R001.0512;25416 R001.0495;25517 R001.0513;25575 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (49313) 16777216, degreeTerms% "04782 1;04786 -1;16694 -1;16791 -1;18027 -1;18164 -1;21649 -1;21672 -1;21934 -1;22004 -1;18216 -1;18298 -1;22181 -1;22271 -1;22326 -1;22404 -1;24333 -1;24381 -1;24480 -1;24516 -1;24765 -1;24820 -1;25062 -1;25101 -1;25318 -1;25347 -1;24886 -1;24941 -1;25362 -1;25398 -1;25428 -1;25457 -1;25517 -1;25575 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04786 R001.0465;16694 R001.0515;16791 R001.0468;18027 R001.0499;18164 R001.0469;21649 R001.0516;21672 R001.0472;21934 R001.0501;22004 R001.0473;18216 R001.0517;18298 R001.0476;22181 R001.0503;22271 R001.0477;22326 R001.0518;22404 R001.0480;24333 R001.0505;24381 R001.0481;24480 R001.0519;24516 R001.0484;24765 R001.0507;24820 R001.0485;25062 R001.0520;25101 R001.0488;25318 R001.0509;25347 R001.0489;24886 R001.0521;24941 R001.0492;25362 R001.0511;25398 R001.0493;25428 R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (80921) 16777216, degreeTerms% "04782 1;04785 -1;16707 -1;16802 -1;18034 -1;18179 -1;21649 -1;21672 -1;21934 -1;22004 -1;18231 -1;18322 -1;22198 -1;22298 -1;22326 -1;22404 -1;24333 -1;24381 -1;24501 -1;24530 -1;24773 -1;24828 -1;25062 -1;25101 -1;25318 -1;25347 -1;24903 -1;24958 -1;25380 -1;25416 -1;25428 -1;25457 -1;25517 -1;25575 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04785 R001.0465;16707 R001.0531;16802 R001.0470;18034 R001.0500;18179 R001.0471;21649 R001.0516;21672 R001.0472;21934 R001.0501;22004 R001.0473;18231 R001.0524;18322 R001.0478;22198 R001.0504;22298 R001.0479;22326 R001.0518;22404 R001.0480;24333 R001.0505;24381 R001.0481;24501 R001.0528;24530 R001.0530;24773 R001.0508;24828 R001.0487;25062 R001.0520;25101 R001.0488;25318 R001.0509;25347 R001.0489;24903 R001.0526;24958 R001.0494;25380 R001.0512;25416 R001.0495;25428 R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1633713) 67108864, degreeTerms% "04782 1;04784 -1;16722 -1;16815 -1;21685 -1;21708 -1;18216 -1;18298 -1;22181 -1;22271 -1;18231 -1;18322 -1;22198 -1;22298 -1;22326 -1;22404 -1;24333 -1;24381 -1;24543 -1;24570 -1;25155 -1;25201 -1;24886 -1;24941 -1;25362 -1;25398 -1;24903 -1;24958 -1;25380 -1;25416 -1;25428 -1;25457 -1;25517 -1;25575 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04784 R001.0465;16722 R001.0523;16815 R001.0474;21685 R001.0502;21708 R001.0475;18216 R001.0517;18298 R001.0476;22181 R001.0503;22271 R001.0477;18231 R001.0524;18322 R001.0478;22198 R001.0504;22298 R001.0479;22326 R001.0518;22404 R001.0480;24333 R001.0505;24381 R001.0481;24543 R001.0532;24570 R001.0490;25155 R001.0510;25201 R001.0491;24886 R001.0521;24941 R001.0492;25362 R001.0511;25398 R001.0493;24903 R001.0526;24958 R001.0494;25380 R001.0512;25416 R001.0495;25428 R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-757789) 16777216, degreeTerms% "04782 1;04783 -1;21762 -1;24139 -1;22104 -1;24201 -1;24480 -1;24516 -1;24765 -1;24820 -1;24501 -1;24530 -1;24773 -1;24828 -1;25062 -1;25101 -1;25318 -1;25347 -1;24543 -1;24570 -1;25155 -1;25201 -1;24886 -1;24941 -1;25362 -1;25398 -1;24903 -1;24958 -1;25380 -1;25416 -1;25428 -1;25457 -1;25517 -1;25575 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04783 R001.0465;21762 R001.0527;24139 R001.0529;22104 R001.0506;24201 R001.0483;24480 R001.0519;24516 R001.0484;24765 R001.0507;24820 R001.0485;24501 R001.0528;24530 R001.0530;24773 R001.0508;24828 R001.0487;25062 R001.0520;25101 R001.0488;25318 R001.0509;25347 R001.0489;24543 R001.0532;24570 R001.0490;25155 R001.0510;25201 R001.0491;24886 R001.0521;24941 R001.0492;25362 R001.0511;25398 R001.0493;24903 R001.0526;24958 R001.0494;25380 R001.0512;25416 R001.0495;25428 R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2493457) 33554432, degreeTerms% "00106 1;00110 -1;00324 -1;00570 -2;00713 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00110 P001.0443;00324 P001.0481;00570 P001.0478;00570 P001.0482;00713 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4083347) 67108864, degreeTerms% "00106 1;00107 -1;00379 -1;00570 -1;00641 -1;00713 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00107 P001.0569;00379 P001.0477;00570 P001.0478;00641 P001.0479;00713 P001.0480"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-4083347) 67108864, degreeTerms% "00106 1;00107 -1;00379 -1;00570 -1;00641 -1;00713 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00318 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-253225) 33554432, degreeTerms% "00318 1;00325 -1;00901 -1;02459 -1;01478 -2;02857 -2;02304 -1;03368 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00325 P001.0481;00901 P001.0566;01478 P001.0524;01478 P001.0525;02304 P001.0526;02459 P003.0965;02857 P001.0528;02857 P001.0570;03368 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00318 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3475143) 67108864, degreeTerms% "00318 1;00319 -1;01989 -1;02459 -1;02603 -2;02857 -2;03122 -1;03368 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00319 P001.0481;01989 P001.0537;02459 P003.0965;02603 P001.0573;02857 P001.0528;02603 P001.0536;02857 P001.0570;03122 P001.0534;03368 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00318 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-498401) 67108864, degreeTerms% "00318 1;00321 -1;01136 -1;01478 -1;02603 -1;02857 -1;02061 -1;02304 -1;03122 -1;03368 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00321 P001.0571;01136 P001.0572;01478 P001.0524;02061 P001.0532;02304 P001.0526;02603 P001.0573;02857 P001.0528;03122 P001.0534;03368 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-498401) 67108864, degreeTerms% "00318 1;00321 -1;01136 -1;01478 -1;02603 -1;02857 -1;02061 -1;02304 -1;03122 -1;03368 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-89591) 2097152, degreeTerms% "01982 1;01985 -1;04794 -1;06173 -1;07115 -2;08822 -2;11992 -1;12112 -1;07225 -1;12352 -1;09826 -2;12613 -2;13067 -1;13373 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01985 P002.0921;04794 P002.0938;06173 P002.0923;07115 P002.0939;08822 P002.0925;07115 P002.0940;08822 P002.0927;11992 P002.0941;12112 P002.0929;07225 P002.0942;12352 P002.0931;09826 P002.0943;12613 P002.0933;09826 P002.0944;12613 P002.0935;13067 P002.0945;13373 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3590667) 67108864, degreeTerms% "01982 1;01989 -1;04547 -1;06173 -1;06358 -2;08822 -2;09170 -1;12112 -1;12302 -1;12352 -1;12534 -2;12613 -2;13014 -1;13373 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01989 P002.0921;04547 P002.0922;06173 P002.0923;06358 P002.0924;08822 P002.0925;06358 P002.0926;08822 P002.0927;09170 P002.0928;12112 P002.0929;12302 P002.0955;12352 P002.0931;12534 P002.0932;12613 P002.0933;12534 P002.0934;12613 P002.0935;13014 P002.0936;13373 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1050683) 33554432, degreeTerms% "01982 1;01984 -1;05105 -1;07115 -1;06358 -1;08822 -1;08633 -1;11992 -1;09170 -1;12112 -1;09526 -1;09826 -1;12534 -1;12613 -1;12758 -1;13067 -1;13014 -1;13373 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01984 P002.0946;05105 P002.0947;06358 P002.0924;07115 P002.0939;08822 P002.0925;08633 P002.0948;09170 P002.0928;11992 P002.0941;12112 P002.0929;09526 P002.0949;12534 P002.0932;09826 P002.0943;12613 P002.0933;12758 P002.0950;13014 P002.0936;13067 P002.0945;13373 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1050683) 33554432, degreeTerms% "01982 1;01984 -1;05105 -1;07115 -1;06358 -1;08822 -1;08633 -1;11992 -1;09170 -1;12112 -1;09526 -1;09826 -1;12534 -1;12613 -1;12758 -1;13067 -1;13014 -1;13373 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4556019) 67108864, degreeTerms% "01982 1;01983 -1;06035 -1;07225 -1;12302 -1;12352 -1;09526 -2;09826 -2;12534 -2;12613 -2;12758 -1;13067 -1;13014 -1;13373 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01983 P002.0921;06035 P002.0951;12302 P002.0955;07225 P002.0942;12352 P002.0931;09526 P002.0949;12534 P002.0932;09826 P002.0943;12613 P002.0933;09526 P002.0952;12534 P002.0934;09826 P002.0944;12613 P002.0935;12758 P002.0950;13014 P002.0936;13067 P002.0945;13373 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (393225) 33554432, degreeTerms% "00317 1;00324 -1;00900 -1;01477 -2;02303 -1;02457 -1;02855 -2;03367 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00324 P001.0481;00900 P001.0523;01477 P001.0524;01477 P001.0525;02303 P001.0526;02457 P001.0527;02855 P001.0528;02855 P001.0570;03367 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (364989) 67108864, degreeTerms% "00317 1;00320 -1;01135 -1;01477 -1;02060 -1;02303 -1;02601 -1;02855 -1;03121 -1;03367 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00320 P001.0571;01135 P001.0572;01477 P001.0524;02060 P001.0532;02303 P001.0526;02601 P001.0573;02855 P001.0528;03121 P001.0534;03367 P001.0530"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (364989) 67108864, degreeTerms% "00317 1;00320 -1;01135 -1;01477 -1;02060 -1;02303 -1;02601 -1;02855 -1;03121 -1;03367 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1180853) 33554432, degreeTerms% "00317 1;00318 -1;01982 -1;02457 -1;02601 -2;02855 -2;03121 -1;03367 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00318 P001.0481;01982 P001.0537;02457 P001.0527;02601 P001.0573;02855 P001.0528;02601 P001.0536;02855 P001.0570;03121 P001.0534;03367 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-485557) 33554432, degreeTerms% "00893 1;00901 -1;03840 -1;04866 -1;04133 -2;05708 -2;04648 -1;06864 -1;04864 -1;07332 -1;05706 -2;07918 -2;06863 -1;08164 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00901 P001.0523;03840 P004.1448;04133 P001.0539;04133 P001.0540;04648 P001.0541;04864 P001.0542;05706 P001.0543;05706 P001.0574;06863 P001.0545;04866 R001.0533;05708 P001.0547;05708 P001.0575;06864 P001.0549;07332 P001.0550;07918 P001.0551;07918 P001.0552;08164 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-39539) 8388608, degreeTerms% "00893 1;00894 -1;04793 -1;04866 -1;05507 -2;05708 -2;06664 -1;06864 -1;07222 -1;07332 -1;07718 -2;07918 -2;08074 -1;08164 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00894 P001.0523;04793 P001.0579;04866 R001.0533;05507 P001.0558;05708 P001.0547;05507 P001.0564;05708 P001.0575;06664 P001.0559;06864 P001.0549;07222 P001.0568;07332 P001.0550;07718 P001.0560;07918 P001.0551;07718 P001.0565;07918 P001.0552;08074 P001.0561;08164 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5897) 67108864, degreeTerms% "00893 1;00897 -1;03974 -1;04133 -1;05507 -1;05708 -1;04567 -1;04648 -1;06664 -1;06864 -1;05505 -1;05706 -1;07718 -1;07918 -1;06663 -1;06863 -1;08074 -1;08164 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00897 P001.0576;03974 P001.0554;04133 P001.0539;04567 P001.0555;04648 P001.0541;05505 P001.0556;05706 P001.0543;06663 P001.0557;06863 P001.0545;05507 P001.0558;05708 P001.0547;06664 P001.0559;06864 P001.0549;07718 P001.0560;07918 P001.0551;08074 P001.0561;08164 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5897) 67108864, degreeTerms% "00893 1;00897 -1;03974 -1;04133 -1;05507 -1;05708 -1;04567 -1;04648 -1;06664 -1;06864 -1;05505 -1;05706 -1;07718 -1;07918 -1;06663 -1;06863 -1;08074 -1;08164 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-220819) 8388608, degreeTerms% "00893 1;00895 -1;04790 -1;04864 -1;07222 -1;07332 -1;05505 -2;05706 -2;07718 -2;07918 -2;06663 -1;06863 -1;08074 -1;08164 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00895 P001.0523;04790 P001.0567;04864 P001.0542;05505 P001.0556;05706 P001.0543;05505 P001.0563;05706 P001.0574;06663 P001.0557;06863 P001.0545;07222 P001.0568;07332 P001.0550;07718 P001.0560;07918 P001.0551;07718 P001.0565;07918 P001.0552;08074 P001.0561;08164 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-349873) 67108864, degreeTerms% "04789 1;04794 -1;16192 -1;16752 -1;16793 -2;18166 -2;21673 -1;22005 -1;16816 -1;21710 -1;18301 -2;22274 -2;22405 -1;24382 -1;24141 -1;24202 -1;24520 -2;24821 -2;25102 -1;25348 -1;24571 -1;25203 -1;24943 -2;25400 -2;25458 -1;25576 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04794 R001.0465;16192 R001.0466;16752 R001.0467;16793 R001.0468;18166 R001.0469;16793 R001.0470;18166 R001.0471;21673 R001.0472;22005 R001.0473;16816 R001.0474;21710 R001.0475;18301 R001.0476;22274 R001.0477;18301 R001.0478;22274 R001.0479;22405 R001.0480;24382 R001.0481;24141 R001.0529;24202 R001.0483;24520 R001.0484;24821 R001.0485;24520 R001.0486;24821 R001.0487;25102 R001.0488;25348 R001.0489;24571 R001.0490;25203 R001.0491;24943 R001.0492;25400 R001.0493;24943 R001.0494;25400 R001.0495;25458 R001.0496;25576 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1601901) 33554432, degreeTerms% "04789 1;04793 -1;16409 -1;16752 -1;18028 -2;18166 -2;21935 -1;22005 -1;21687 -1;21710 -1;22183 -2;22274 -2;24334 -1;24382 -1;22105 -1;24202 -1;24766 -2;24821 -2;25319 -1;25348 -1;25157 -1;25203 -1;25364 -2;25400 -2;25518 -1;25576 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04793 R001.0465;16409 R001.0498;16752 R001.0467;18028 R001.0499;18166 R001.0469;18028 R001.0500;18166 R001.0471;21935 R001.0501;22005 R001.0473;21687 R001.0502;21710 R001.0475;22183 R001.0503;22274 R001.0477;22183 R001.0504;22274 R001.0479;24334 R001.0505;24382 R001.0481;22105 R001.0506;24202 R001.0483;24766 R001.0507;24821 R001.0485;24766 R001.0508;24821 R001.0487;25319 R001.0509;25348 R001.0489;25157 R001.0510;25203 R001.0491;25364 R001.0511;25400 R001.0493;25364 R001.0512;25400 R001.0495;25518 R001.0513;25576 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2328947) 67108864, degreeTerms% "04789 1;04792 -1;16696 -1;16793 -1;18028 -1;18166 -1;21650 -1;21673 -1;21935 -1;22005 -1;18218 -1;18301 -1;22183 -1;22274 -1;22327 -1;22405 -1;24334 -1;24382 -1;24483 -1;24520 -1;24766 -1;24821 -1;25063 -1;25102 -1;25319 -1;25348 -1;24888 -1;24943 -1;25364 -1;25400 -1;25429 -1;25458 -1;25518 -1;25576 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04792 R001.0514;16696 R001.0515;16793 R001.0468;18028 R001.0499;18166 R001.0469;21650 R001.0516;21673 R001.0472;21935 R001.0501;22005 R001.0473;18218 R001.0517;18301 R001.0476;22183 R001.0503;22274 R001.0477;22327 R001.0518;22405 R001.0480;24334 R001.0505;24382 R001.0481;24483 R001.0519;24520 R001.0484;24766 R001.0507;24821 R001.0485;25063 R001.0520;25102 R001.0488;25319 R001.0509;25348 R001.0489;24888 R001.0521;24943 R001.0492;25364 R001.0511;25400 R001.0493;25429 R001.0522;25458 R001.0496;25518 R001.0513;25576 R001.0497"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2328947) 67108864, degreeTerms% "04789 1;04792 -1;16696 -1;16793 -1;18028 -1;18166 -1;21650 -1;21673 -1;21935 -1;22005 -1;18218 -1;18301 -1;22183 -1;22274 -1;22327 -1;22405 -1;24334 -1;24382 -1;24483 -1;24520 -1;24766 -1;24821 -1;25063 -1;25102 -1;25319 -1;25348 -1;24888 -1;24943 -1;25364 -1;25400 -1;25429 -1;25458 -1;25518 -1;25576 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04144
end
