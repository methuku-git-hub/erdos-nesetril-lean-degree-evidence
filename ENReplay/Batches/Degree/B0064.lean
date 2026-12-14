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
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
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

/- ENReplay.Batches.Degree.B0064 -/
section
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
end

/- ENReplay.Batches.Degree.B0065 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-819783) 16777216, degreeTerms% "04789 1;04791 -1;16723 -1;16816 -1;21687 -1;21710 -1;18218 -2;18301 -2;22183 -2;22274 -2;22327 -1;22405 -1;24334 -1;24382 -1;24544 -1;24571 -1;25157 -1;25203 -1;24888 -2;24943 -2;25364 -2;25400 -2;25429 -1;25458 -1;25518 -1;25576 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04791 R001.0465;16723 R001.0523;16816 R001.0474;21687 R001.0502;21710 R001.0475;18218 R001.0517;18301 R001.0476;22183 R001.0503;22274 R001.0477;18218 R001.0524;18301 R001.0478;22183 R001.0504;22274 R001.0479;22327 R001.0518;22405 R001.0480;24334 R001.0505;24382 R001.0481;24544 R001.0532;24571 R001.0490;25157 R001.0510;25203 R001.0491;24888 R001.0521;24943 R001.0492;25364 R001.0511;25400 R001.0493;24888 R001.0526;24943 R001.0494;25364 R001.0512;25400 R001.0495;25429 R001.0522;25458 R001.0496;25518 R001.0513;25576 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3015137) 67108864, degreeTerms% "04789 1;04790 -1;21763 -1;24141 -1;22105 -1;24202 -1;24483 -2;24520 -2;24766 -2;24821 -2;25063 -1;25102 -1;25319 -1;25348 -1;24544 -1;24571 -1;25157 -1;25203 -1;24888 -2;24943 -2;25364 -2;25400 -2;25429 -1;25458 -1;25518 -1;25576 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04790 R001.0465;21763 R001.0527;24141 R001.0529;22105 R001.0506;24202 R001.0483;24483 R001.0519;24520 R001.0484;24766 R001.0507;24821 R001.0485;24483 R001.0528;24520 R001.0486;24766 R001.0508;24821 R001.0487;25063 R001.0520;25102 R001.0488;25319 R001.0509;25348 R001.0489;24544 R001.0532;24571 R001.0490;25157 R001.0510;25203 R001.0491;24888 R001.0521;24943 R001.0492;25364 R001.0511;25400 R001.0493;24888 R001.0526;24943 R001.0494;25364 R001.0512;25400 R001.0495;25429 R001.0522;25458 R001.0496;25518 R001.0513;25576 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-389983) 33554432, degreeTerms% "00348 1;00358 -1;00919 -1;01494 -1;01572 -1;02319 -1;02445 -1;02834 -1;02954 -1;03387 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00358 P001.0481;00919 P001.0523;01494 P001.0524;01572 P001.0525;02319 P001.0526;02445 P001.0577;02834 P001.0528;02954 P001.0570;03387 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (105829) 4194304, degreeTerms% "00348 1;00354 -1;01156 -1;01494 -1;02080 -1;02319 -1;02580 -1;02834 -1;03141 -1;03387 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00354 P001.0481;01156 P001.0572;01494 P001.0524;02080 P001.0532;02319 P001.0526;02580 P001.0573;02834 P001.0528;03141 P001.0534;03387 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1065201) 67108864, degreeTerms% "00348 1;00351 -1;01198 -1;01572 -1;02080 -1;02319 -1;02656 -1;02954 -1;03141 -1;03387 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00351 P001.0481;01198 P001.0535;01572 P001.0525;02080 P001.0532;02319 P001.0526;02656 P001.0536;02954 P001.0570;03141 P001.0534;03387 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (261907) 16777216, degreeTerms% "00348 1;00349 -1;01874 -1;02445 -1;02580 -1;02834 -1;02656 -1;02954 -1;03141 -1;03387 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00349 P001.0481;01874 P001.0537;02445 P001.0577;02580 P001.0573;02834 P001.0528;02656 P001.0536;02954 P001.0570;03141 P001.0534;03387 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1432887) 67108864, degreeTerms% "00905 1;00920 -1;03844 -1;04871 -1;04139 -1;05715 -1;04162 -1;05754 -1;04653 -1;06877 -1;04859 -1;07337 -1;05699 -1;07924 -1;05748 -1;07956 -1;06869 -1;08169 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00920 P001.0523;03844 P004.1448;04139 P001.0539;04162 P001.0540;04653 P001.0541;04859 P001.0578;05699 P001.0543;05748 P001.0574;06869 P001.0545;04871 R001.0533;05715 P001.0547;05754 P001.0548;06877 P001.0549;07337 P001.0550;07924 P001.0551;07956 P001.0552;08169 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1098083) 33554432, degreeTerms% "00905 1;00906 -1;04800 -1;04871 -1;05514 -1;05715 -1;05591 -1;05754 -1;06677 -1;06877 -1;07227 -1;07337 -1;07724 -1;07924 -1;07756 -1;07956 -1;08079 -1;08169 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00906 P001.0523;04800 P001.0579;04871 R001.0533;05514 P001.0558;05715 P001.0547;05591 P001.0564;05754 P001.0548;06677 P001.0559;06877 P001.0549;07227 P001.0568;07337 P001.0550;07724 P001.0560;07924 P001.0551;07756 P001.0565;07956 P001.0552;08079 P001.0561;08169 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-800477) 67108864, degreeTerms% "00905 1;00915 -1;03980 -1;04139 -1;05514 -1;05715 -1;04572 -1;04653 -1;06677 -1;06877 -1;05498 -1;05699 -1;07724 -1;07924 -1;06669 -1;06869 -1;08079 -1;08169 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00915 P001.0523;03980 P001.0554;04139 P001.0539;04572 P001.0555;04653 P001.0541;05498 P001.0556;05699 P001.0543;06669 P001.0557;06869 P001.0545;05514 P001.0558;05715 P001.0547;06677 P001.0559;06877 P001.0549;07724 P001.0560;07924 P001.0551;08079 P001.0561;08169 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1023303) 67108864, degreeTerms% "00905 1;00911 -1;04005 -1;04162 -1;05591 -1;05754 -1;04572 -1;04653 -1;06677 -1;06877 -1;05547 -1;05748 -1;07756 -1;07956 -1;06669 -1;06869 -1;08079 -1;08169 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00911 P001.0523;04005 P001.0562;04162 P001.0540;04572 P001.0555;04653 P001.0541;05547 P001.0563;05748 P001.0574;06669 P001.0557;06869 P001.0545;05591 P001.0564;05754 P001.0548;06677 P001.0559;06877 P001.0549;07756 P001.0565;07956 P001.0552;08079 P001.0561;08169 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-710781) 33554432, degreeTerms% "00905 1;00908 -1;04758 -1;04859 -1;07227 -1;07337 -1;05498 -1;05699 -1;07724 -1;07924 -1;05547 -1;05748 -1;07756 -1;07956 -1;06669 -1;06869 -1;08079 -1;08169 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00908 P001.0523;04758 P001.0567;04859 P001.0578;05498 P001.0556;05699 P001.0543;05547 P001.0563;05748 P001.0574;06669 P001.0557;06869 P001.0545;07227 P001.0568;07337 P001.0550;07724 P001.0560;07924 P001.0551;07756 P001.0565;07956 P001.0552;08079 P001.0561;08169 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1898611) 67108864, degreeTerms% "04795 1;04801 -1;16193 -1;16754 -1;16794 -1;18167 -1;16804 -1;18180 -1;21674 -1;22006 -1;16818 -1;21711 -1;18302 -1;22275 -1;18323 -1;22299 -1;22407 -1;24383 -1;24140 -1;24203 -1;24519 -1;24822 -1;24531 -1;24829 -1;25103 -1;25349 -1;24573 -1;25204 -1;24944 -1;25401 -1;24959 -1;25417 -1;25460 -1;25577 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04801 R001.0465;16193 R001.0466;16754 R001.0467;16794 R001.0468;18167 R001.0469;16804 R001.0470;18180 R001.0471;21674 R001.0472;22006 R001.0473;16818 R001.0474;21711 R001.0475;18302 R001.0476;22275 R001.0477;18323 R001.0478;22299 R001.0479;22407 R001.0480;24383 R001.0481;24140 R001.0482;24203 R001.0483;24519 R001.0484;24822 R001.0485;24531 R001.0486;24829 R001.0487;25103 R001.0488;25349 R001.0489;24573 R001.0490;25204 R001.0491;24944 R001.0492;25401 R001.0493;24959 R001.0494;25417 R001.0495;25460 R001.0496;25577 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-238317) 4194304, degreeTerms% "04795 1;04800 -1;16410 -1;16754 -1;18029 -1;18167 -1;18035 -1;18180 -1;21936 -1;22006 -1;21688 -1;21711 -1;22184 -1;22275 -1;22199 -1;22299 -1;24335 -1;24383 -1;22099 -1;24203 -1;24767 -1;24822 -1;24774 -1;24829 -1;25320 -1;25349 -1;25158 -1;25204 -1;25365 -1;25401 -1;25381 -1;25417 -1;25519 -1;25577 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04800 R001.0465;16410 R001.0498;16754 R001.0467;18029 R001.0499;18167 R001.0469;18035 R001.0500;18180 R001.0471;21936 R001.0501;22006 R001.0473;21688 R001.0502;21711 R001.0475;22184 R001.0503;22275 R001.0477;22199 R001.0504;22299 R001.0479;24335 R001.0505;24383 R001.0481;22099 R001.0506;24203 R001.0483;24767 R001.0507;24822 R001.0485;24774 R001.0508;24829 R001.0487;25320 R001.0509;25349 R001.0489;25158 R001.0510;25204 R001.0491;25365 R001.0511;25401 R001.0493;25381 R001.0512;25417 R001.0495;25519 R001.0513;25577 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (417185) 16777216, degreeTerms% "04795 1;04799 -1;16697 -1;16794 -1;18029 -1;18167 -1;21651 -1;21674 -1;21936 -1;22006 -1;18219 -1;18302 -1;22184 -1;22275 -1;22329 -1;22407 -1;24335 -1;24383 -1;24482 -1;24519 -1;24767 -1;24822 -1;25064 -1;25103 -1;25320 -1;25349 -1;24889 -1;24944 -1;25365 -1;25401 -1;25431 -1;25460 -1;25519 -1;25577 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04799 R001.0465;16697 R001.0515;16794 R001.0468;18029 R001.0499;18167 R001.0469;21651 R001.0516;21674 R001.0472;21936 R001.0501;22006 R001.0473;18219 R001.0517;18302 R001.0476;22184 R001.0503;22275 R001.0477;22329 R001.0518;22407 R001.0480;24335 R001.0505;24383 R001.0481;24482 R001.0519;24519 R001.0484;24767 R001.0507;24822 R001.0485;25064 R001.0520;25103 R001.0488;25320 R001.0509;25349 R001.0489;24889 R001.0521;24944 R001.0492;25365 R001.0511;25401 R001.0493;25431 R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-766677) 33554432, degreeTerms% "04795 1;04798 -1;16708 -1;16804 -1;18035 -1;18180 -1;21651 -1;21674 -1;21936 -1;22006 -1;18232 -1;18323 -1;22199 -1;22299 -1;22329 -1;22407 -1;24335 -1;24383 -1;24496 -1;24531 -1;24774 -1;24829 -1;25064 -1;25103 -1;25320 -1;25349 -1;24904 -1;24959 -1;25381 -1;25417 -1;25431 -1;25460 -1;25519 -1;25577 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04798 R001.0465;16708 R001.0531;16804 R001.0470;18035 R001.0500;18180 R001.0471;21651 R001.0516;21674 R001.0472;21936 R001.0501;22006 R001.0473;18232 R001.0524;18323 R001.0478;22199 R001.0504;22299 R001.0479;22329 R001.0518;22407 R001.0480;24335 R001.0505;24383 R001.0481;24496 R001.0528;24531 R001.0486;24774 R001.0508;24829 R001.0487;25064 R001.0520;25103 R001.0488;25320 R001.0509;25349 R001.0489;24904 R001.0526;24959 R001.0494;25381 R001.0512;25417 R001.0495;25431 R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2774107) 33554432, degreeTerms% "04795 1;04797 -1;16725 -1;16818 -1;21688 -1;21711 -1;18219 -1;18302 -1;22184 -1;22275 -1;18232 -1;18323 -1;22199 -1;22299 -1;22329 -1;22407 -1;24335 -1;24383 -1;24545 -1;24573 -1;25158 -1;25204 -1;24889 -1;24944 -1;25365 -1;25401 -1;24904 -1;24959 -1;25381 -1;25417 -1;25431 -1;25460 -1;25519 -1;25577 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04797 R001.0465;16725 R001.0523;16818 R001.0474;21688 R001.0502;21711 R001.0475;18219 R001.0517;18302 R001.0476;22184 R001.0503;22275 R001.0477;18232 R001.0524;18323 R001.0478;22199 R001.0504;22299 R001.0479;22329 R001.0518;22407 R001.0480;24335 R001.0505;24383 R001.0481;24545 R001.0532;24573 R001.0490;25158 R001.0510;25204 R001.0491;24889 R001.0521;24944 R001.0492;25365 R001.0511;25401 R001.0493;24904 R001.0526;24959 R001.0494;25381 R001.0512;25417 R001.0495;25431 R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3299049) 33554432, degreeTerms% "04795 1;04796 -1;21756 -1;24140 -1;22099 -1;24203 -1;24482 -1;24519 -1;24767 -1;24822 -1;24496 -1;24531 -1;24774 -1;24829 -1;25064 -1;25103 -1;25320 -1;25349 -1;24545 -1;24573 -1;25158 -1;25204 -1;24889 -1;24944 -1;25365 -1;25401 -1;24904 -1;24959 -1;25381 -1;25417 -1;25431 -1;25460 -1;25519 -1;25577 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04796 R001.0465;21756 R001.0534;24140 R001.0482;22099 R001.0506;24203 R001.0483;24482 R001.0519;24519 R001.0484;24767 R001.0507;24822 R001.0485;24496 R001.0528;24531 R001.0486;24774 R001.0508;24829 R001.0487;25064 R001.0520;25103 R001.0488;25320 R001.0509;25349 R001.0489;24545 R001.0532;24573 R001.0490;25158 R001.0510;25204 R001.0491;24889 R001.0521;24944 R001.0492;25365 R001.0511;25401 R001.0493;24904 R001.0526;24959 R001.0494;25381 R001.0512;25417 R001.0495;25431 R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1636475) 33554432, degreeTerms% "01927 1;01931 -1;04808 -1;06148 -1;07128 -1;08773 -1;07188 -1;08787 -1;11974 -1;12077 -1;07239 -1;12371 -1;09854 -1;12645 -1;09980 -1;12734 -1;13088 -1;13354 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01931 P002.0921;04808 P002.0938;06148 P002.0923;07128 P002.0939;08773 P002.0925;07188 P002.0940;08787 P002.0927;11974 P002.0941;12077 P002.0929;07239 P002.0942;12371 P002.0931;09854 P002.0943;12645 P002.0933;09980 P002.0944;12734 P002.0935;13088 P002.0945;13354 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6235713) 67108864, degreeTerms% "01927 1;01936 -1;04530 -1;06148 -1;06309 -1;08773 -1;06330 -1;08787 -1;09138 -1;12077 -1;12312 -1;12371 -1;12543 -1;12645 -1;12584 -1;12734 -1;12995 -1;13354 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01936 P002.0921;04530 P002.0922;06148 P002.0923;06309 P002.0924;08773 P002.0925;06330 P002.0926;08787 P002.0927;09138 P002.0928;12077 P002.0929;12312 P002.0930;12371 P002.0931;12543 P003.0963;12645 P002.0933;12584 P002.0954;12734 P002.0935;12995 P002.0936;13354 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-836999) 8388608, degreeTerms% "01927 1;01930 -1;05098 -1;07128 -1;06309 -1;08773 -1;08585 -1;11974 -1;09138 -1;12077 -1;09532 -1;09854 -1;12543 -1;12645 -1;12779 -1;13088 -1;12995 -1;13354 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01930 P002.0921;05098 P002.0947;06309 P002.0924;07128 P002.0939;08773 P002.0925;08585 P002.0948;09138 P002.0928;11974 P002.0941;12077 P002.0929;09532 P003.0960;12543 P003.0963;09854 P002.0943;12645 P002.0933;12779 P002.0950;12995 P002.0936;13088 P002.0945;13354 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1053853) 33554432, degreeTerms% "01927 1;01929 -1;05203 -1;07188 -1;06330 -1;08787 -1;08585 -1;11974 -1;09138 -1;12077 -1;09599 -1;09980 -1;12584 -1;12734 -1;12779 -1;13088 -1;12995 -1;13354 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01929 P002.0921;05203 P002.0956;06330 P002.0926;07188 P002.0940;08787 P002.0927;08585 P002.0948;09138 P002.0928;11974 P002.0941;12077 P002.0929;09599 P002.0952;12584 P002.0954;09980 P002.0944;12734 P002.0935;12779 P002.0950;12995 P002.0936;13088 P002.0945;13354 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1450599) 33554432, degreeTerms% "01927 1;01928 -1;05985 -1;07239 -1;12312 -1;12371 -1;09532 -1;09854 -1;12543 -1;12645 -1;09599 -1;09980 -1;12584 -1;12734 -1;12779 -1;13088 -1;12995 -1;13354 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01928 P002.0921;05985 P002.0951;12312 P002.0930;07239 P002.0942;12371 P002.0931;09532 P003.0960;12543 P003.0963;09854 P002.0943;12645 P002.0933;09599 P002.0952;12584 P002.0954;09980 P002.0944;12734 P002.0935;12779 P002.0950;12995 P002.0936;13088 P002.0945;13354 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2056885) 67108864, degreeTerms% "04802 1;04808 -1;16194 -1;16756 -1;16796 -1;18169 -1;16807 -1;18182 -1;21675 -1;22008 -1;16819 -1;21714 -1;18306 -1;22280 -1;18327 -1;22304 -1;22409 -1;24388 -1;24137 -1;24192 -1;24524 -1;24826 -1;24535 -1;24833 -1;25107 -1;25353 -1;24576 -1;25209 -1;24949 -1;25407 -1;24964 -1;25421 -1;25465 -1;25578 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04808 R001.0465;16194 R001.0466;16756 R001.0467;16796 R001.0468;18169 R001.0469;16807 R001.0470;18182 R001.0471;21675 R001.0472;22008 R001.0473;16819 R001.0474;21714 R001.0475;18306 R001.0476;22280 R001.0477;18327 R001.0478;22304 R001.0479;22409 R001.0480;24388 R001.0481;24137 R001.0529;24192 R001.0483;24524 R001.0484;24826 R001.0485;24535 R001.0530;24833 R001.0487;25107 R001.0488;25353 R001.0489;24576 R001.0490;25209 R001.0491;24949 R001.0492;25407 R001.0493;24964 R001.0494;25421 R001.0495;25465 R001.0496;25578 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (480925) 33554432, degreeTerms% "04802 1;04807 -1;16405 -1;16756 -1;18031 -1;18169 -1;18037 -1;18182 -1;21938 -1;22008 -1;21690 -1;21714 -1;22189 -1;22280 -1;22204 -1;22304 -1;24340 -1;24388 -1;22095 -1;24192 -1;24771 -1;24826 -1;24778 -1;24833 -1;25324 -1;25353 -1;25163 -1;25209 -1;25371 -1;25407 -1;25385 -1;25421 -1;25520 -1;25578 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04807 R001.0465;16405 R001.0498;16756 R001.0467;18031 R001.0499;18169 R001.0469;18037 R001.0500;18182 R001.0471;21938 R001.0501;22008 R001.0473;21690 R001.0502;21714 R001.0475;22189 R001.0503;22280 R001.0477;22204 R001.0504;22304 R001.0479;24340 R001.0505;24388 R001.0481;22095 R001.0506;24192 R001.0483;24771 R001.0507;24826 R001.0485;24778 R001.0508;24833 R001.0487;25324 R001.0509;25353 R001.0489;25163 R001.0510;25209 R001.0491;25371 R001.0511;25407 R001.0493;25385 R001.0512;25421 R001.0495;25520 R001.0513;25578 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (864275) 67108864, degreeTerms% "04802 1;04806 -1;16700 -1;16796 -1;18031 -1;18169 -1;21652 -1;21675 -1;21938 -1;22008 -1;18223 -1;18306 -1;22189 -1;22280 -1;22331 -1;22409 -1;24340 -1;24388 -1;24487 -1;24524 -1;24771 -1;24826 -1;25068 -1;25107 -1;25324 -1;25353 -1;24894 -1;24949 -1;25371 -1;25407 -1;25436 -1;25465 -1;25520 -1;25578 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04806 R001.0465;16700 R001.0515;16796 R001.0468;18031 R001.0499;18169 R001.0469;21652 R001.0516;21675 R001.0472;21938 R001.0501;22008 R001.0473;18223 R001.0517;18306 R001.0476;22189 R001.0503;22280 R001.0477;22331 R001.0518;22409 R001.0480;24340 R001.0505;24388 R001.0481;24487 R001.0519;24524 R001.0484;24771 R001.0507;24826 R001.0485;25068 R001.0520;25107 R001.0488;25324 R001.0509;25353 R001.0489;24894 R001.0521;24949 R001.0492;25371 R001.0511;25407 R001.0493;25436 R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3741545) 67108864, degreeTerms% "04802 1;04805 -1;16711 -1;16807 -1;18037 -1;18182 -1;21652 -1;21675 -1;21938 -1;22008 -1;18236 -1;18327 -1;22204 -1;22304 -1;22331 -1;22409 -1;24340 -1;24388 -1;24505 -1;24535 -1;24778 -1;24833 -1;25068 -1;25107 -1;25324 -1;25353 -1;24909 -1;24964 -1;25385 -1;25421 -1;25436 -1;25465 -1;25520 -1;25578 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04805 R001.0465;16711 R001.0531;16807 R001.0470;18037 R001.0500;18182 R001.0471;21652 R001.0516;21675 R001.0472;21938 R001.0501;22008 R001.0473;18236 R001.0524;18327 R001.0478;22204 R001.0504;22304 R001.0479;22331 R001.0518;22409 R001.0480;24340 R001.0505;24388 R001.0481;24505 R001.0528;24535 R001.0530;24778 R001.0508;24833 R001.0487;25068 R001.0520;25107 R001.0488;25324 R001.0509;25353 R001.0489;24909 R001.0526;24964 R001.0494;25385 R001.0512;25421 R001.0495;25436 R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1556171) 33554432, degreeTerms% "04802 1;04804 -1;16726 -1;16819 -1;21690 -1;21714 -1;18223 -1;18306 -1;22189 -1;22280 -1;18236 -1;18327 -1;22204 -1;22304 -1;22331 -1;22409 -1;24340 -1;24388 -1;24547 -1;24576 -1;25163 -1;25209 -1;24894 -1;24949 -1;25371 -1;25407 -1;24909 -1;24964 -1;25385 -1;25421 -1;25436 -1;25465 -1;25520 -1;25578 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04804 R001.0465;16726 R001.0523;16819 R001.0474;21690 R001.0502;21714 R001.0475;18223 R001.0517;18306 R001.0476;22189 R001.0503;22280 R001.0477;18236 R001.0524;18327 R001.0478;22204 R001.0504;22304 R001.0479;22331 R001.0518;22409 R001.0480;24340 R001.0505;24388 R001.0481;24547 R001.0532;24576 R001.0490;25163 R001.0510;25209 R001.0491;24894 R001.0521;24949 R001.0492;25371 R001.0511;25407 R001.0493;24909 R001.0526;24964 R001.0494;25385 R001.0512;25421 R001.0495;25436 R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (564919) 67108864, degreeTerms% "04802 1;04803 -1;21760 -1;24137 -1;22095 -1;24192 -1;24487 -1;24524 -1;24771 -1;24826 -1;24505 -1;24535 -1;24778 -1;24833 -1;25068 -1;25107 -1;25324 -1;25353 -1;24547 -1;24576 -1;25163 -1;25209 -1;24894 -1;24949 -1;25371 -1;25407 -1;24909 -1;24964 -1;25385 -1;25421 -1;25436 -1;25465 -1;25520 -1;25578 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04803 R001.0465;21760 R001.0527;24137 R001.0529;22095 R001.0506;24192 R001.0483;24487 R001.0519;24524 R001.0484;24771 R001.0507;24826 R001.0485;24505 R001.0528;24535 R001.0530;24778 R001.0508;24833 R001.0487;25068 R001.0520;25107 R001.0488;25324 R001.0509;25353 R001.0489;24547 R001.0532;24576 R001.0490;25163 R001.0510;25209 R001.0491;24894 R001.0521;24949 R001.0492;25371 R001.0511;25407 R001.0493;24909 R001.0526;24964 R001.0494;25385 R001.0512;25421 R001.0495;25436 R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2140605) 33554432, degreeTerms% "00093 1;00094 -1;00393 -1;00556 -1;00650 -1;00700 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00094 P001.0443;00393 P001.0483;00556 P001.0482;00650 P001.0479;00700 P001.0480"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1228027) 67108864, degreeTerms% "00093 1;00102 -1;00311 -1;00556 -1;00547 -1;00700 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00102 P001.0443;00311 P001.0481;00547 P001.0478;00556 P001.0482;00700 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3522607) 67108864, degreeTerms% "00093 1;00097 -1;00370 -1;00650 -1;00547 -1;00700 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00097 P001.0443;00370 P001.0477;00547 P001.0478;00650 P001.0479;00700 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-361927) 16777216, degreeTerms% "00384 1;00394 -1;00937 -1;02474 -1;01515 -1;02899 -1;01594 -1;03016 -1;02340 -1;03459 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00394 P001.0481;00937 P001.0566;01515 P001.0524;01594 P001.0525;02340 P001.0526;02474 P003.0965;02899 P001.0528;03016 P001.0529;03459 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows04176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-213571) 16777216, degreeTerms% "00384 1;00385 -1;02010 -1;02474 -1;02599 -1;02899 -1;02748 -1;03016 -1;03213 -1;03459 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00385 P001.0481;02010 P001.0537;02474 P003.0965;02599 P001.0533;02899 P001.0528;02748 P001.0581;03016 P001.0529;03213 P001.0534;03459 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3757) 262144, degreeTerms% "00384 1;00390 -1;01132 -1;01515 -1;02599 -1;02899 -1;02102 -1;02340 -1;03213 -1;03459 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00390 P001.0481;01132 P001.0531;01515 P001.0524;02102 P001.0532;02340 P001.0526;02599 P001.0533;02899 P001.0528;03213 P001.0534;03459 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (211911) 67108864, degreeTerms% "00384 1;00387 -1;01213 -1;01594 -1;02748 -1;03016 -1;02102 -1;02340 -1;03213 -1;03459 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00387 P001.0481;01213 P001.0580;01594 P001.0525;02102 P001.0532;02340 P001.0526;02748 P001.0581;03016 P001.0529;03213 P001.0534;03459 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-268487) 33554432, degreeTerms% "02001 1;02005 -1;04815 -1;06187 -1;07122 -1;08836 -1;07174 -1;08885 -1;11999 -1;12130 -1;07245 -1;12358 -1;09840 -1;12627 -1;09966 -1;12723 -1;13104 -1;13380 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02005 P002.0921;04815 P002.0938;06187 P002.0923;07122 P002.0939;08836 P002.0925;07174 P002.0940;08885 P002.0927;11999 P002.0941;12130 P002.0929;07245 P002.0942;12358 P002.0931;09840 P002.0943;12627 P002.0933;09966 P002.0944;12723 P002.0935;13104 P002.0945;13380 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1620955) 33554432, degreeTerms% "02001 1;02010 -1;04553 -1;06187 -1;06344 -1;08836 -1;06379 -1;08885 -1;09150 -1;12130 -1;12308 -1;12358 -1;12533 -1;12627 -1;12577 -1;12723 -1;13021 -1;13380 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02010 P002.0921;04553 P002.0922;06187 P002.0923;06344 P002.0924;08836 P002.0925;06379 P002.0926;08885 P002.0927;09150 P002.0928;12130 P002.0929;12308 P002.0955;12358 P002.0931;12533 P003.0963;12627 P002.0933;12577 P003.0964;12723 P002.0935;13021 P002.0936;13380 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-386363) 16777216, degreeTerms% "02001 1;02004 -1;05077 -1;07122 -1;06344 -1;08836 -1;08605 -1;11999 -1;09150 -1;12130 -1;09525 -1;09840 -1;12533 -1;12627 -1;12795 -1;13104 -1;13021 -1;13380 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02004 P002.0921;05077 P002.0947;06344 P002.0924;07122 P002.0939;08836 P002.0925;08605 P002.0948;09150 P002.0928;11999 P002.0941;12130 P002.0929;09525 P003.0960;12533 P003.0963;09840 P002.0943;12627 P002.0933;12795 P002.0950;13021 P002.0936;13104 P002.0945;13380 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-690847) 33554432, degreeTerms% "02001 1;02003 -1;05140 -1;07174 -1;06379 -1;08885 -1;08605 -1;11999 -1;09150 -1;12130 -1;09585 -1;09966 -1;12577 -1;12723 -1;12795 -1;13104 -1;13021 -1;13380 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02003 P002.0921;05140 P002.0956;06379 P002.0926;07174 P002.0940;08885 P002.0927;08605 P002.0948;09150 P002.0928;11999 P002.0941;12130 P002.0929;09585 P003.0962;12577 P003.0964;09966 P002.0944;12723 P002.0935;12795 P002.0950;13021 P002.0936;13104 P002.0945;13380 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-257305) 67108864, degreeTerms% "02001 1;02002 -1;06049 -1;07245 -1;12308 -1;12358 -1;09525 -1;09840 -1;12533 -1;12627 -1;09585 -1;09966 -1;12577 -1;12723 -1;12795 -1;13104 -1;13021 -1;13380 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02002 P002.0921;06049 P002.0951;12308 P002.0955;07245 P002.0942;12358 P002.0931;09525 P003.0960;12533 P003.0963;09840 P002.0943;12627 P002.0933;09585 P003.0962;12577 P003.0964;09966 P002.0944;12723 P002.0935;12795 P002.0950;13021 P002.0936;13104 P002.0945;13380 P002.0937"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2179515) 67108864, degreeTerms% "00383 1;00393 -1;00936 -1;01514 -1;01593 -1;02339 -1;02472 -1;02897 -1;03015 -1;03458 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00393 P001.0481;00936 P001.0523;01514 P001.0524;01593 P001.0525;02339 P001.0526;02472 P001.0527;02897 P001.0528;03015 P001.0529;03458 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1648269) 67108864, degreeTerms% "00383 1;00389 -1;01130 -1;01514 -1;02101 -1;02339 -1;02596 -1;02897 -1;03212 -1;03458 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00389 P001.0481;01130 P001.0531;01514 P001.0524;02101 P001.0532;02339 P001.0526;02596 P001.0533;02897 P001.0528;03212 P001.0534;03458 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (858635) 67108864, degreeTerms% "00383 1;00386 -1;01211 -1;01593 -1;02101 -1;02339 -1;02745 -1;03015 -1;03212 -1;03458 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00386 P001.0481;01211 P001.0580;01593 P001.0525;02101 P001.0532;02339 P001.0526;02745 P001.0581;03015 P001.0529;03212 P001.0534;03458 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5221357) 67108864, degreeTerms% "00383 1;00384 -1;02001 -1;02472 -1;02596 -1;02897 -1;02745 -1;03015 -1;03212 -1;03458 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00384 P001.0481;02001 P001.0537;02472 P001.0527;02596 P001.0533;02897 P001.0528;02745 P001.0581;03015 P001.0529;03212 P001.0534;03458 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (69943) 33554432, degreeTerms% "00926 1;00937 -1;03850 -1;04877 -1;04145 -1;05729 -1;04169 -1;05775 -1;04659 -1;06905 -1;04875 -1;07351 -1;05727 -1;07944 -1;05774 -1;07976 -1;06904 -1;08192 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00937 P001.0523;03850 P004.1448;04145 P001.0539;04169 P001.0540;04659 P001.0541;04875 P001.0542;05727 P001.0543;05774 P001.0544;06904 P001.0545;04877 R001.0533;05729 P001.0547;05775 P001.0548;06905 P001.0549;07351 P001.0550;07944 P001.0551;07976 P001.0552;08192 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-27683) 67108864, degreeTerms% "00926 1;00927 -1;04814 -1;04877 -1;05528 -1;05729 -1;05605 -1;05775 -1;06705 -1;06905 -1;07241 -1;07351 -1;07744 -1;07944 -1;07776 -1;07976 -1;08102 -1;08192 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00927 P001.0523;04814 P001.0579;04877 R001.0533;05528 P001.0558;05729 P001.0547;05605 P001.0564;05775 P001.0548;06705 P001.0559;06905 P001.0549;07241 P001.0568;07351 P001.0550;07744 P001.0560;07944 P001.0551;07776 P001.0565;07976 P001.0552;08102 P001.0561;08192 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (143965) 67108864, degreeTerms% "00926 1;00933 -1;03987 -1;04145 -1;05528 -1;05729 -1;04579 -1;04659 -1;06705 -1;06905 -1;05526 -1;05727 -1;07744 -1;07944 -1;06704 -1;06904 -1;08102 -1;08192 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00933 P001.0523;03987 P001.0554;04145 P001.0539;04579 P001.0555;04659 P001.0541;05526 P001.0556;05727 P001.0543;06704 P001.0557;06904 P001.0545;05528 P001.0558;05729 P001.0547;06705 P001.0559;06905 P001.0549;07744 P001.0560;07944 P001.0551;08102 P001.0561;08192 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-113787) 33554432, degreeTerms% "00926 1;00930 -1;04012 -1;04169 -1;05605 -1;05775 -1;04579 -1;04659 -1;06705 -1;06905 -1;05603 -1;05774 -1;07776 -1;07976 -1;06704 -1;06904 -1;08102 -1;08192 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00930 P001.0523;04012 P001.0562;04169 P001.0540;04579 P001.0555;04659 P001.0541;05603 P001.0563;05774 P001.0544;06704 P001.0557;06904 P001.0545;05605 P001.0564;05775 P001.0548;06705 P001.0559;06905 P001.0549;07776 P001.0565;07976 P001.0552;08102 P001.0561;08192 P001.0553"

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

end EN.Certificate.ReplayDegreeRows.Rows04192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-111693) 8388608, degreeTerms% "00926 1;00928 -1;04810 -1;04875 -1;07241 -1;07351 -1;05526 -1;05727 -1;07744 -1;07944 -1;05603 -1;05774 -1;07776 -1;07976 -1;06704 -1;06904 -1;08102 -1;08192 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00928 P001.0523;04810 P001.0567;04875 P001.0542;05526 P001.0556;05727 P001.0543;05603 P001.0563;05774 P001.0544;06704 P001.0557;06904 P001.0545;07241 P001.0568;07351 P001.0550;07744 P001.0560;07944 P001.0551;07776 P001.0565;07976 P001.0552;08102 P001.0561;08192 P001.0553"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-461321) 67108864, degreeTerms% "04809 1;04815 -1;16195 -1;16757 -1;16795 -1;18171 -1;16805 -1;18184 -1;21676 -1;22011 -1;16820 -1;21712 -1;18304 -1;22277 -1;18325 -1;22301 -1;22412 -1;24389 -1;24142 -1;24205 -1;24522 -1;24827 -1;24534 -1;24834 -1;25108 -1;25354 -1;24577 -1;25208 -1;24948 -1;25406 -1;24963 -1;25420 -1;25466 -1;25579 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04815 R001.0465;16195 R001.0466;16757 R001.0467;16795 R001.0468;18171 R001.0469;16805 R001.0470;18184 R001.0471;21676 R001.0472;22011 R001.0473;16820 R001.0474;21712 R001.0475;18304 R001.0476;22277 R001.0477;18325 R001.0478;22301 R001.0479;22412 R001.0480;24389 R001.0481;24142 R001.0529;24205 R001.0483;24522 R001.0484;24827 R001.0485;24534 R001.0530;24834 R001.0487;25108 R001.0488;25354 R001.0489;24577 R001.0490;25208 R001.0491;24948 R001.0492;25406 R001.0493;24963 R001.0494;25420 R001.0495;25466 R001.0496;25579 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1049431) 67108864, degreeTerms% "04809 1;04814 -1;16411 -1;16757 -1;18033 -1;18171 -1;18039 -1;18184 -1;21941 -1;22011 -1;21689 -1;21712 -1;22186 -1;22277 -1;22201 -1;22301 -1;24341 -1;24389 -1;22106 -1;24205 -1;24772 -1;24827 -1;24779 -1;24834 -1;25325 -1;25354 -1;25162 -1;25208 -1;25370 -1;25406 -1;25384 -1;25420 -1;25521 -1;25579 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04814 R001.0465;16411 R001.0498;16757 R001.0467;18033 R001.0499;18171 R001.0469;18039 R001.0500;18184 R001.0471;21941 R001.0501;22011 R001.0473;21689 R001.0502;21712 R001.0475;22186 R001.0503;22277 R001.0477;22201 R001.0504;22301 R001.0479;24341 R001.0505;24389 R001.0481;22106 R001.0506;24205 R001.0483;24772 R001.0507;24827 R001.0485;24779 R001.0508;24834 R001.0487;25325 R001.0509;25354 R001.0489;25162 R001.0510;25208 R001.0491;25370 R001.0511;25406 R001.0493;25384 R001.0512;25420 R001.0495;25521 R001.0513;25579 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (234257) 33554432, degreeTerms% "04809 1;04813 -1;16698 -1;16795 -1;18033 -1;18171 -1;21653 -1;21676 -1;21941 -1;22011 -1;18221 -1;18304 -1;22186 -1;22277 -1;22334 -1;22412 -1;24341 -1;24389 -1;24485 -1;24522 -1;24772 -1;24827 -1;25069 -1;25108 -1;25325 -1;25354 -1;24893 -1;24948 -1;25370 -1;25406 -1;25437 -1;25466 -1;25521 -1;25579 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04813 R001.0465;16698 R001.0515;16795 R001.0468;18033 R001.0499;18171 R001.0469;21653 R001.0516;21676 R001.0472;21941 R001.0501;22011 R001.0473;18221 R001.0517;18304 R001.0476;22186 R001.0503;22277 R001.0477;22334 R001.0518;22412 R001.0480;24341 R001.0505;24389 R001.0481;24485 R001.0519;24522 R001.0484;24772 R001.0507;24827 R001.0485;25069 R001.0520;25108 R001.0488;25325 R001.0509;25354 R001.0489;24893 R001.0521;24948 R001.0492;25370 R001.0511;25406 R001.0493;25437 R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1999) 524288, degreeTerms% "04809 1;04812 -1;16709 -1;16805 -1;18039 -1;18184 -1;21653 -1;21676 -1;21941 -1;22011 -1;18234 -1;18325 -1;22201 -1;22301 -1;22334 -1;22412 -1;24341 -1;24389 -1;24503 -1;24534 -1;24779 -1;24834 -1;25069 -1;25108 -1;25325 -1;25354 -1;24908 -1;24963 -1;25384 -1;25420 -1;25437 -1;25466 -1;25521 -1;25579 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04812 R001.0465;16709 R001.0531;16805 R001.0470;18039 R001.0500;18184 R001.0471;21653 R001.0516;21676 R001.0472;21941 R001.0501;22011 R001.0473;18234 R001.0524;18325 R001.0478;22201 R001.0504;22301 R001.0479;22334 R001.0518;22412 R001.0480;24341 R001.0505;24389 R001.0481;24503 R001.0528;24534 R001.0530;24779 R001.0508;24834 R001.0487;25069 R001.0520;25108 R001.0488;25325 R001.0509;25354 R001.0489;24908 R001.0526;24963 R001.0494;25384 R001.0512;25420 R001.0495;25437 R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (450527) 33554432, degreeTerms% "04809 1;04811 -1;16728 -1;16820 -1;21689 -1;21712 -1;18221 -1;18304 -1;22186 -1;22277 -1;18234 -1;18325 -1;22201 -1;22301 -1;22334 -1;22412 -1;24341 -1;24389 -1;24548 -1;24577 -1;25162 -1;25208 -1;24893 -1;24948 -1;25370 -1;25406 -1;24908 -1;24963 -1;25384 -1;25420 -1;25437 -1;25466 -1;25521 -1;25579 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04811 R001.0465;16728 R001.0523;16820 R001.0474;21689 R001.0502;21712 R001.0475;18221 R001.0517;18304 R001.0476;22186 R001.0503;22277 R001.0477;18234 R001.0524;18325 R001.0478;22201 R001.0504;22301 R001.0479;22334 R001.0518;22412 R001.0480;24341 R001.0505;24389 R001.0481;24548 R001.0532;24577 R001.0490;25162 R001.0510;25208 R001.0491;24893 R001.0521;24948 R001.0492;25370 R001.0511;25406 R001.0493;24908 R001.0526;24963 R001.0494;25384 R001.0512;25420 R001.0495;25437 R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-460063) 33554432, degreeTerms% "04809 1;04810 -1;21764 -1;24142 -1;22106 -1;24205 -1;24485 -1;24522 -1;24772 -1;24827 -1;24503 -1;24534 -1;24779 -1;24834 -1;25069 -1;25108 -1;25325 -1;25354 -1;24548 -1;24577 -1;25162 -1;25208 -1;24893 -1;24948 -1;25370 -1;25406 -1;24908 -1;24963 -1;25384 -1;25420 -1;25437 -1;25466 -1;25521 -1;25579 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04810 R001.0465;21764 R001.0527;24142 R001.0529;22106 R001.0506;24205 R001.0483;24485 R001.0519;24522 R001.0484;24772 R001.0507;24827 R001.0485;24503 R001.0528;24534 R001.0530;24779 R001.0508;24834 R001.0487;25069 R001.0520;25108 R001.0488;25325 R001.0509;25354 R001.0489;24548 R001.0532;24577 R001.0490;25162 R001.0510;25208 R001.0491;24893 R001.0521;24948 R001.0492;25370 R001.0511;25406 R001.0493;24908 R001.0526;24963 R001.0494;25384 R001.0512;25420 R001.0495;25437 R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-262167) 67108864, degreeTerms% "00411 1;00418 -1;00952 -1;01631 -2;02368 -1;02431 -1;02939 -2;03475 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00418 P001.0481;00952 P001.0523;01631 P001.0524;01631 P001.0525;02368 P001.0526;02431 P001.0577;02939 P001.0528;02939 P001.0570;03475 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-84467) 67108864, degreeTerms% "00411 1;00414 -1;01253 -1;01631 -1;02160 -1;02368 -1;02635 -1;02939 -1;03229 -1;03475 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00414 P001.0571;01253 P001.0572;01631 P001.0524;02160 P001.0532;02368 P001.0526;02635 P001.0573;02939 P001.0528;03229 P001.0534;03475 P001.0530"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-84467) 67108864, degreeTerms% "00411 1;00414 -1;01253 -1;01631 -1;02160 -1;02368 -1;02635 -1;02939 -1;03229 -1;03475 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-345069) 33554432, degreeTerms% "00411 1;00412 -1;01839 -1;02431 -1;02635 -2;02939 -2;03229 -1;03475 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00412 P001.0481;01839 P001.0537;02431 P001.0577;02635 P001.0573;02939 P001.0528;02635 P001.0536;02939 P001.0570;03229 P001.0534;03475 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-158587) 33554432, degreeTerms% "00942 1;00953 -1;03855 -1;04888 -1;04181 -2;05782 -2;04670 -1;06943 -1;04853 -1;07357 -1;05741 -2;07982 -2;06911 -1;08198 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00953 P001.0523;03855 P004.1448;04181 P001.0539;04181 P001.0540;04670 P001.0541;04853 P001.0578;05741 P001.0543;05741 P001.0574;06911 P001.0545;04888 R001.0535;05782 R001.0536;05782 P001.0548;06943 P001.0549;07357 P001.0550;07982 P001.0551;07982 P001.0552;08198 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1656457) 33554432, degreeTerms% "00942 1;00943 -1;04820 -1;04888 -1;05619 -2;05782 -2;06743 -1;06943 -1;07247 -1;07357 -1;07782 -2;07982 -2;08108 -1;08198 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00943 P001.0523;04820 P001.0579;04888 R001.0535;05619 P001.0558;05782 R001.0536;05619 P001.0564;05782 P001.0548;06743 P001.0559;06943 P001.0549;07247 P001.0568;07357 P001.0550;07782 P001.0560;07982 P001.0551;07782 P001.0565;07982 P001.0552;08108 P001.0561;08198 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (615681) 67108864, degreeTerms% "00942 1;00948 -1;04024 -1;04181 -1;05619 -1;05782 -1;04597 -1;04670 -1;06743 -1;06943 -1;05540 -1;05741 -1;07782 -1;07982 -1;06711 -1;06911 -1;08108 -1;08198 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00948 P001.0576;04024 P001.0554;04181 P001.0539;04597 P001.0555;04670 P001.0541;05540 P001.0556;05741 P001.0543;06711 P001.0557;06911 P001.0545;05619 P001.0558;05782 R001.0536;06743 P001.0559;06943 P001.0549;07782 P001.0560;07982 P001.0551;08108 P001.0561;08198 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (615681) 67108864, degreeTerms% "00942 1;00948 -1;04024 -1;04181 -1;05619 -1;05782 -1;04597 -1;04670 -1;06743 -1;06943 -1;05540 -1;05741 -1;07782 -1;07982 -1;06711 -1;06911 -1;08108 -1;08198 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-519473) 16777216, degreeTerms% "00942 1;00945 -1;04752 -1;04853 -1;07247 -1;07357 -1;05540 -2;05741 -2;07782 -2;07982 -2;06711 -1;06911 -1;08108 -1;08198 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00945 P001.0523;04752 P001.0567;04853 P001.0578;05540 P001.0556;05741 P001.0543;05540 P001.0563;05741 P001.0574;06711 P001.0557;06911 P001.0545;07247 P001.0568;07357 P001.0550;07782 P001.0560;07982 P001.0551;07782 P001.0565;07982 P001.0552;08108 P001.0561;08198 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04208
end
end
