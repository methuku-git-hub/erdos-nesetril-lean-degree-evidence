module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.R001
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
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
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2347335) 33554432, degreeTerms% "00459 1;00460 -1;02019 -1;02501 -1;02727 -2;03070 -2;03269 -1;03515 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00460 P001.0481;02019 P001.0537;02501 P001.0527;02727 P001.0533;03070 P001.0528;02727 P001.0581;03070 P001.0570;03269 P001.0606;03515 P001.0605"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-84825) 16777216, degreeTerms% "00986 1;00994 -1;03870 -1;04898 -1;04199 -2;05812 -2;04685 -1;07007 -1;04896 -1;07403 -1;05810 -2;08062 -2;07006 -1;08224 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00994 P001.0523;03870 P004.1448;04199 P001.0539;04199 P001.0540;04685 P001.0541;04896 P001.0542;05810 P001.0543;05810 P001.0574;07006 P001.0545;04898 R001.0533;05812 P001.0547;05812 P001.0575;07007 P001.0549;07403 P001.0550;08062 P001.0551;08062 P001.0552;08224 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-392625) 67108864, degreeTerms% "00986 1;00987 -1;04850 -1;04898 -1;05668 -2;05812 -2;06807 -1;07007 -1;07293 -1;07403 -1;07862 -2;08062 -2;08134 -1;08224 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00987 P001.0523;04850 P001.0579;04898 R001.0533;05668 P001.0558;05812 P001.0547;05668 P001.0564;05812 P001.0575;06807 P001.0559;07007 P001.0549;07293 P001.0568;07403 P001.0550;07862 P001.0560;08062 P001.0551;07862 P001.0565;08062 P001.0552;08134 P001.0561;08224 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (494259) 67108864, degreeTerms% "00986 1;00990 -1;04051 -1;04199 -1;05668 -1;05812 -1;04621 -1;04685 -1;06807 -1;07007 -1;05666 -1;05810 -1;07862 -1;08062 -1;06806 -1;07006 -1;08134 -1;08224 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00990 P001.0576;04051 P001.0554;04199 P001.0539;04621 P001.0555;04685 P001.0541;05666 P001.0556;05810 P001.0543;06806 P001.0557;07006 P001.0545;05668 P001.0558;05812 P001.0547;06807 P001.0559;07007 P001.0549;07862 P001.0560;08062 P001.0551;08134 P001.0561;08224 P001.0553"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (494259) 67108864, degreeTerms% "00986 1;00990 -1;04051 -1;04199 -1;05668 -1;05812 -1;04621 -1;04685 -1;06807 -1;07007 -1;05666 -1;05810 -1;07862 -1;08062 -1;06806 -1;07006 -1;08134 -1;08224 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-831159) 16777216, degreeTerms% "00986 1;00988 -1;04847 -1;04896 -1;07293 -1;07403 -1;05666 -2;05810 -2;07862 -2;08062 -2;06806 -1;07006 -1;08134 -1;08224 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00988 P001.0523;04847 P001.0567;04896 P001.0542;05666 P001.0556;05810 P001.0543;05666 P001.0563;05810 P001.0574;06806 P001.0557;07006 P001.0545;07293 P001.0568;07403 P001.0550;07862 P001.0560;08062 P001.0551;07862 P001.0565;08062 P001.0552;08134 P001.0561;08224 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-503355) 67108864, degreeTerms% "04846 1;04851 -1;16202 -1;16772 -1;16811 -2;18199 -2;21683 -1;22027 -1;16833 -1;21726 -1;18337 -2;22316 -2;22434 -1;24411 -1;24144 -1;24211 -1;24539 -2;24855 -2;25124 -1;25361 -1;24598 -1;25235 -1;24983 -2;25426 -2;25479 -1;25585 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04851 R001.0465;16202 R001.0466;16772 R001.0467;16811 R001.0468;18199 R001.0469;16811 R001.0470;18199 R001.0471;21683 R001.0472;22027 R001.0473;16833 R001.0474;21726 R001.0475;18337 R001.0476;22316 R001.0477;18337 R001.0478;22316 R001.0479;22434 R001.0480;24411 R001.0481;24144 R001.0529;24211 R001.0483;24539 R001.0484;24855 R001.0485;24539 R001.0486;24855 R001.0487;25124 R001.0488;25361 R001.0489;24598 R001.0490;25235 R001.0491;24983 R001.0492;25426 R001.0493;24983 R001.0494;25426 R001.0495;25479 R001.0496;25585 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (17817) 67108864, degreeTerms% "04846 1;04850 -1;16414 -1;16772 -1;18054 -2;18199 -2;21957 -1;22027 -1;21701 -1;21726 -1;22216 -2;22316 -2;24363 -1;24411 -1;22107 -1;24211 -1;24800 -2;24855 -2;25332 -1;25361 -1;25189 -1;25235 -1;25390 -2;25426 -2;25527 -1;25585 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04850 R001.0465;16414 R001.0498;16772 R001.0467;18054 R001.0499;18199 R001.0469;18054 R001.0500;18199 R001.0471;21957 R001.0501;22027 R001.0473;21701 R001.0502;21726 R001.0475;22216 R001.0503;22316 R001.0477;22216 R001.0504;22316 R001.0479;24363 R001.0505;24411 R001.0481;22107 R001.0506;24211 R001.0483;24800 R001.0507;24855 R001.0485;24800 R001.0508;24855 R001.0487;25332 R001.0509;25361 R001.0489;25189 R001.0510;25235 R001.0491;25390 R001.0511;25426 R001.0493;25390 R001.0512;25426 R001.0495;25527 R001.0513;25585 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (579957) 67108864, degreeTerms% "04846 1;04849 -1;16716 -1;16811 -1;18054 -1;18199 -1;21663 -1;21683 -1;21957 -1;22027 -1;18246 -1;18337 -1;22216 -1;22316 -1;22356 -1;22434 -1;24363 -1;24411 -1;24510 -1;24539 -1;24800 -1;24855 -1;25085 -1;25124 -1;25332 -1;25361 -1;24928 -1;24983 -1;25390 -1;25426 -1;25450 -1;25479 -1;25527 -1;25585 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04849 R001.0514;16716 R001.0515;16811 R001.0468;18054 R001.0499;18199 R001.0469;21663 R001.0516;21683 R001.0472;21957 R001.0501;22027 R001.0473;18246 R001.0517;18337 R001.0476;22216 R001.0503;22316 R001.0477;22356 R001.0518;22434 R001.0480;24363 R001.0505;24411 R001.0481;24510 R001.0519;24539 R001.0484;24800 R001.0507;24855 R001.0485;25085 R001.0520;25124 R001.0488;25332 R001.0509;25361 R001.0489;24928 R001.0521;24983 R001.0492;25390 R001.0511;25426 R001.0493;25450 R001.0522;25479 R001.0496;25527 R001.0513;25585 R001.0497"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (579957) 67108864, degreeTerms% "04846 1;04849 -1;16716 -1;16811 -1;18054 -1;18199 -1;21663 -1;21683 -1;21957 -1;22027 -1;18246 -1;18337 -1;22216 -1;22316 -1;22356 -1;22434 -1;24363 -1;24411 -1;24510 -1;24539 -1;24800 -1;24855 -1;25085 -1;25124 -1;25332 -1;25361 -1;24928 -1;24983 -1;25390 -1;25426 -1;25450 -1;25479 -1;25527 -1;25585 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2379) 33554432, degreeTerms% "04846 1;04848 -1;16743 -1;16833 -1;21701 -1;21726 -1;18246 -2;18337 -2;22216 -2;22316 -2;22356 -1;22434 -1;24363 -1;24411 -1;24561 -1;24598 -1;25189 -1;25235 -1;24928 -2;24983 -2;25390 -2;25426 -2;25450 -1;25479 -1;25527 -1;25585 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04848 R001.0465;16743 R001.0523;16833 R001.0474;21701 R001.0502;21726 R001.0475;18246 R001.0517;18337 R001.0476;22216 R001.0503;22316 R001.0477;18246 R001.0524;18337 R001.0478;22216 R001.0504;22316 R001.0479;22356 R001.0518;22434 R001.0480;24363 R001.0505;24411 R001.0481;24561 R001.0532;24598 R001.0490;25189 R001.0510;25235 R001.0491;24928 R001.0521;24983 R001.0492;25390 R001.0511;25426 R001.0493;24928 R001.0526;24983 R001.0494;25390 R001.0512;25426 R001.0495;25450 R001.0522;25479 R001.0496;25527 R001.0513;25585 R001.0497"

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
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-129191) 8388608, degreeTerms% "04846 1;04847 -1;21765 -1;24144 -1;22107 -1;24211 -1;24510 -2;24539 -2;24800 -2;24855 -2;25085 -1;25124 -1;25332 -1;25361 -1;24561 -1;24598 -1;25189 -1;25235 -1;24928 -2;24983 -2;25390 -2;25426 -2;25450 -1;25479 -1;25527 -1;25585 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04847 R001.0465;21765 R001.0527;24144 R001.0529;22107 R001.0506;24211 R001.0483;24510 R001.0519;24539 R001.0484;24800 R001.0507;24855 R001.0485;24510 R001.0528;24539 R001.0486;24800 R001.0508;24855 R001.0487;25085 R001.0520;25124 R001.0488;25332 R001.0509;25361 R001.0489;24561 R001.0532;24598 R001.0490;25189 R001.0510;25235 R001.0491;24928 R001.0521;24983 R001.0492;25390 R001.0511;25426 R001.0493;24928 R001.0526;24983 R001.0494;25390 R001.0512;25426 R001.0495;25450 R001.0522;25479 R001.0496;25527 R001.0513;25585 R001.0497"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-577283) 33554432, degreeTerms% "02431 1;02435 -1;04857 -1;07301 -1;07330 -2;10057 -2;12449 -1;13144 -1;07361 -1;12475 -1;10144 -2;13239 -2;13293 -1;14557 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02435 P003.1073;04857 P003.1074;07301 P003.1075;07330 P003.1076;10057 P003.1077;07330 P003.1078;10057 P003.1079;12449 P003.1080;13144 P003.1081;07361 P003.1082;12475 P003.1083;10144 P003.1084;13239 P003.1085;10144 P003.1086;13239 P003.1087;13293 P003.1088;14557 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7047) 524288, degreeTerms% "02431 1;02434 -1;06073 -1;07301 -1;09618 -2;10057 -2;12835 -1;13144 -1;12377 -1;12475 -1;12880 -2;13239 -2;14496 -1;14557 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02434 P003.1073;06073 P003.1090;07301 P003.1075;09618 P003.1091;10057 P003.1077;09618 P003.1092;10057 P003.1079;12835 P003.1093;13144 P003.1081;12377 P003.1094;12475 P003.1083;12880 P003.1095;13239 P003.1085;12880 P003.1096;13239 P003.1087;14496 P003.1097;14557 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (245) 131072, degreeTerms% "02431 1;02433 -1;06167 -1;07330 -1;09618 -1;10057 -1;12340 -1;12449 -1;12835 -1;13144 -1;09672 -1;10144 -1;12880 -1;13239 -1;12934 -1;13293 -1;14496 -1;14557 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02433 P003.1098;06167 P003.1099;07330 P003.1076;09618 P003.1091;10057 P003.1077;12340 P003.1100;12449 P003.1080;12835 P003.1093;13144 P003.1081;09672 P003.1101;10144 P003.1084;12880 P003.1095;13239 P003.1085;12934 P003.1102;13293 P003.1088;14496 P003.1097;14557 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (245) 131072, degreeTerms% "02431 1;02433 -1;06167 -1;07330 -1;09618 -1;10057 -1;12340 -1;12449 -1;12835 -1;13144 -1;09672 -1;10144 -1;12880 -1;13239 -1;12934 -1;13293 -1;14496 -1;14557 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-257975) 33554432, degreeTerms% "02431 1;02432 -1;06193 -1;07361 -1;12377 -1;12475 -1;09672 -2;10144 -2;12880 -2;13239 -2;12934 -1;13293 -1;14496 -1;14557 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02432 P003.1073;06193 P003.1103;07361 P003.1082;12377 P003.1094;12475 P003.1083;09672 P003.1101;10144 P003.1084;12880 P003.1095;13239 P003.1085;09672 P003.1104;10144 P003.1086;12880 P003.1096;13239 P003.1087;12934 P003.1102;13293 P003.1088;14496 P003.1097;14557 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1537433) 33554432, degreeTerms% "04852 1;04857 -1;16203 -1;16834 -1;16840 -2;18343 -2;21733 -1;22435 -1;16846 -1;21739 -1;18358 -2;22452 -2;22461 -1;24436 -1;24455 -1;24599 -1;24608 -2;25024 -2;25278 -1;25538 -1;24614 -1;25286 -1;25034 -2;25547 -2;25557 -1;25605 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04857 P003.1074;16203 R001.0543;16834 R001.0544;16840 R001.0545;18343 R001.0546;16840 R001.0547;18343 R001.0548;21733 R001.0549;22435 R001.0550;16846 R001.0551;21739 R001.0552;18358 R001.0553;22452 R001.0554;18358 R001.0555;22452 R001.0556;22461 R001.0557;24436 R001.0558;24455 R001.0559;24599 R001.0560;24608 R001.0561;25024 R001.0562;24608 R001.0563;25024 R001.0564;25278 R001.0565;25538 R001.0566;24614 R001.0567;25286 R001.0568;25034 R001.0569;25547 R001.0570;25034 R001.0571;25547 R001.0572;25557 R001.0573;25605 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (371661) 67108864, degreeTerms% "04852 1;04856 -1;16744 -1;16834 -1;18252 -2;18343 -2;22357 -1;22435 -1;21715 -1;21739 -1;22365 -2;22452 -2;24412 -1;24436 -1;24562 -1;24599 -1;24986 -2;25024 -2;25480 -1;25538 -1;25246 -1;25286 -1;25489 -2;25547 -2;25586 -1;25605 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04856 P003.1074;16744 R001.0575;16834 R001.0544;18252 R001.0576;18343 R001.0546;18252 R001.0577;18343 R001.0548;22357 R001.0578;22435 R001.0550;21715 R001.0579;21739 R001.0552;22365 R001.0580;22452 R001.0554;22365 R001.0581;22452 R001.0556;24412 R001.0582;24436 R001.0558;24562 R001.0583;24599 R001.0560;24986 R001.0584;25024 R001.0562;24986 R001.0585;25024 R001.0564;25480 R001.0586;25538 R001.0566;25246 R001.0587;25286 R001.0568;25489 R001.0588;25547 R001.0570;25489 R001.0589;25547 R001.0572;25586 R001.0590;25605 R001.0574"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (874821) 67108864, degreeTerms% "04852 1;04855 -1;16751 -1;16840 -1;18252 -1;18343 -1;21708 -1;21733 -1;22357 -1;22435 -1;18261 -1;18358 -1;22365 -1;22452 -1;22374 -1;22461 -1;24412 -1;24436 -1;24570 -1;24608 -1;24986 -1;25024 -1;25238 -1;25278 -1;25480 -1;25538 -1;24996 -1;25034 -1;25489 -1;25547 -1;25499 -1;25557 -1;25586 -1;25605 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04855 R001.0591;16751 R001.0592;16840 R001.0545;18252 R001.0576;18343 R001.0546;21708 R001.0593;21733 R001.0549;22357 R001.0578;22435 R001.0550;18261 R001.0594;18358 R001.0553;22365 R001.0580;22452 R001.0554;22374 R001.0595;22461 R001.0557;24412 R001.0582;24436 R001.0558;24570 R001.0596;24608 R001.0561;24986 R001.0584;25024 R001.0562;25238 R001.0597;25278 R001.0565;25480 R001.0586;25538 R001.0566;24996 R001.0598;25034 R001.0569;25489 R001.0588;25547 R001.0570;25499 R001.0599;25557 R001.0573;25586 R001.0590;25605 R001.0574"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (874821) 67108864, degreeTerms% "04852 1;04855 -1;16751 -1;16840 -1;18252 -1;18343 -1;21708 -1;21733 -1;22357 -1;22435 -1;18261 -1;18358 -1;22365 -1;22452 -1;22374 -1;22461 -1;24412 -1;24436 -1;24570 -1;24608 -1;24986 -1;25024 -1;25238 -1;25278 -1;25480 -1;25538 -1;24996 -1;25034 -1;25489 -1;25547 -1;25499 -1;25557 -1;25586 -1;25605 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (982251) 67108864, degreeTerms% "04852 1;04854 -1;16758 -1;16846 -1;21715 -1;21739 -1;18261 -2;18358 -2;22365 -2;22452 -2;22374 -1;22461 -1;24412 -1;24436 -1;24584 -1;24614 -1;25246 -1;25286 -1;24996 -2;25034 -2;25489 -2;25547 -2;25499 -1;25557 -1;25586 -1;25605 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04854 P003.1074;16758 R001.0600;16846 R001.0551;21715 R001.0579;21739 R001.0552;18261 R001.0594;18358 R001.0553;22365 R001.0580;22452 R001.0554;18261 R001.0601;18358 R001.0555;22365 R001.0581;22452 R001.0556;22374 R001.0595;22461 R001.0557;24412 R001.0582;24436 R001.0558;24584 R001.0602;24614 R001.0567;25246 R001.0587;25286 R001.0568;24996 R001.0598;25034 R001.0569;25489 R001.0588;25547 R001.0570;24996 R001.0603;25034 R001.0571;25489 R001.0589;25547 R001.0572;25499 R001.0599;25557 R001.0573;25586 R001.0590;25605 R001.0574"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498743) 67108864, degreeTerms% "04852 1;04853 -1;24139 -1;24455 -1;24562 -1;24599 -1;24570 -2;24608 -2;24986 -2;25024 -2;25238 -1;25278 -1;25480 -1;25538 -1;24584 -1;24614 -1;25246 -1;25286 -1;24996 -2;25034 -2;25489 -2;25547 -2;25499 -1;25557 -1;25586 -1;25605 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04853 P003.1074;24139 R001.0604;24455 R001.0559;24562 R001.0583;24599 R001.0560;24570 R001.0596;24608 R001.0561;24986 R001.0584;25024 R001.0562;24570 R001.0605;24608 R001.0563;24986 R001.0585;25024 R001.0564;25238 R001.0597;25278 R001.0565;25480 R001.0586;25538 R001.0566;24584 R001.0602;24614 R001.0567;25246 R001.0587;25286 R001.0568;24996 R001.0598;25034 R001.0569;25489 R001.0588;25547 R001.0570;24996 R001.0603;25034 R001.0571;25489 R001.0589;25547 R001.0572;25499 R001.0599;25557 R001.0573;25586 R001.0590;25605 R001.0574"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (155849) 67108864, degreeTerms% "02445 1;02448 -1;04862 -1;07307 -2;10062 -1;07342 -2;10076 -2;12455 -2;13157 -2;10149 -1;13252 -2;14562 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02448 P003.1073;04862 P003.1074;07307 P003.1075;07307 P003.1076;10062 P003.1077;07342 P003.1078;10076 P003.1079;12455 P003.1080;13157 P003.1081;07342 P003.1082;12455 P003.1083;10076 P003.1084;13157 P003.1085;10149 P003.1086;13252 P003.1087;13252 P003.1088;14562 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-39653) 16777216, degreeTerms% "02445 1;02447 -1;06092 -1;07307 -1;09623 -1;10062 -1;09630 -1;10076 -1;12842 -2;13157 -2;12347 -1;12455 -1;12893 -1;13252 -1;14501 -1;14562 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02447 P003.1105;06092 P003.1090;07307 P003.1075;09623 P003.1091;10062 P003.1077;09630 P003.1092;10076 P003.1079;12842 P003.1093;13157 P003.1081;12347 P003.1094;12455 P003.1083;12842 P003.1095;13157 P003.1085;12893 P003.1096;13252 P003.1087;14501 P003.1097;14562 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-39653) 16777216, degreeTerms% "02445 1;02447 -1;06092 -1;07307 -1;09623 -1;10062 -1;12347 -1;12455 -1;12842 -2;13157 -2;09630 -1;10076 -1;12893 -1;13252 -1;14501 -1;14562 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02447 P003.1105;06092 P003.1090;07307 P003.1075;09623 P003.1091;10062 P003.1077;09630 P003.1092;10076 P003.1079;12842 P003.1093;13157 P003.1081;12347 P003.1094;12455 P003.1083;12842 P003.1095;13157 P003.1085;12893 P003.1096;13252 P003.1087;14501 P003.1097;14562 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-29635) 16777216, degreeTerms% "02445 1;02446 -1;06180 -1;07342 -1;09630 -1;10076 -1;12347 -1;12455 -1;12842 -1;13157 -1;09677 -1;10149 -1;12893 -2;13252 -2;14501 -1;14562 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02446 P003.1105;06180 P003.1106;07342 P003.1078;09630 P003.1092;10076 P003.1079;12347 P003.1100;12455 P003.1080;12842 P003.1093;13157 P003.1081;09677 P003.1104;10149 P003.1086;12893 P003.1096;13252 P003.1087;12893 P003.1102;13252 P003.1088;14501 P003.1097;14562 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-29635) 16777216, degreeTerms% "02445 1;02446 -1;06180 -1;07342 -1;12347 -1;12455 -1;09630 -1;10076 -1;12842 -1;13157 -1;09677 -1;10149 -1;12893 -2;13252 -2;14501 -1;14562 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02446 P003.1105;06180 P003.1106;07342 P003.1078;09630 P003.1092;10076 P003.1079;12347 P003.1100;12455 P003.1080;12842 P003.1093;13157 P003.1081;09677 P003.1104;10149 P003.1086;12893 P003.1096;13252 P003.1087;12893 P003.1102;13252 P003.1088;14501 P003.1097;14562 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1837) 4194304, degreeTerms% "04858 1;04862 -1;16204 -1;16835 -2;18344 -1;16842 -2;18346 -2;21734 -2;22437 -2;18359 -1;22454 -2;24437 -1;24456 -1;24601 -2;25025 -1;24610 -2;25026 -2;25279 -2;25539 -2;25035 -1;25549 -2;25606 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04862 P003.1074;16204 R001.0543;16835 R001.0544;16835 R001.0545;18344 R001.0546;16842 R001.0547;18346 R001.0548;21734 R001.0549;22437 R001.0550;16842 R001.0551;21734 R001.0552;18346 R001.0553;22437 R001.0554;18359 R001.0555;22454 R001.0556;22454 R001.0557;24437 R001.0558;24456 R001.0606;24601 R001.0560;24601 R001.0561;25025 R001.0562;24610 R001.0607;25026 R001.0564;25279 R001.0565;25539 R001.0566;24610 R001.0567;25279 R001.0568;25026 R001.0569;25539 R001.0570;25035 R001.0571;25549 R001.0572;25549 R001.0573;25606 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (21585) 4194304, degreeTerms% "04858 1;04861 -1;16745 -1;16835 -1;18253 -1;18344 -1;18254 -1;18346 -1;22358 -2;22437 -2;21709 -1;21734 -1;22367 -1;22454 -1;24413 -1;24437 -1;24563 -1;24601 -1;24987 -1;25025 -1;24988 -1;25026 -1;25481 -2;25539 -2;25239 -1;25279 -1;25491 -1;25549 -1;25587 -1;25606 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04861 R001.0608;16745 R001.0575;16835 R001.0544;18253 R001.0576;18344 R001.0546;18254 R001.0577;18346 R001.0548;22358 R001.0578;22437 R001.0550;21709 R001.0579;21734 R001.0552;22358 R001.0580;22437 R001.0554;22367 R001.0581;22454 R001.0556;24413 R001.0582;24437 R001.0558;24563 R001.0583;24601 R001.0560;24987 R001.0584;25025 R001.0562;24988 R001.0585;25026 R001.0564;25481 R001.0586;25539 R001.0566;25239 R001.0587;25279 R001.0568;25481 R001.0588;25539 R001.0570;25491 R001.0589;25549 R001.0572;25587 R001.0590;25606 R001.0574"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (21585) 4194304, degreeTerms% "04858 1;04861 -1;16745 -1;16835 -1;18253 -1;18344 -1;21709 -1;21734 -1;22358 -2;22437 -2;18254 -1;18346 -1;22367 -1;22454 -1;24413 -1;24437 -1;24563 -1;24601 -1;24987 -1;25025 -1;25239 -1;25279 -1;25481 -2;25539 -2;24988 -1;25026 -1;25491 -1;25549 -1;25587 -1;25606 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04861 R001.0608;16745 R001.0575;16835 R001.0544;18253 R001.0576;18344 R001.0546;18254 R001.0577;18346 R001.0548;22358 R001.0578;22437 R001.0550;21709 R001.0579;21734 R001.0552;22358 R001.0580;22437 R001.0554;22367 R001.0581;22454 R001.0556;24413 R001.0582;24437 R001.0558;24563 R001.0583;24601 R001.0560;24987 R001.0584;25025 R001.0562;24988 R001.0585;25026 R001.0564;25481 R001.0586;25539 R001.0566;25239 R001.0587;25279 R001.0568;25481 R001.0588;25539 R001.0570;25491 R001.0589;25549 R001.0572;25587 R001.0590;25606 R001.0574"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (52155) 33554432, degreeTerms% "04858 1;04860 -1;16753 -1;16842 -1;18254 -1;18346 -1;21709 -1;21734 -1;22358 -1;22437 -1;18262 -1;18359 -1;22367 -2;22454 -2;24413 -1;24437 -1;24573 -1;24610 -1;24988 -1;25026 -1;25239 -1;25279 -1;25481 -1;25539 -1;24997 -1;25035 -1;25491 -2;25549 -2;25587 -1;25606 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04860 R001.0608;16753 R001.0609;16842 R001.0547;18254 R001.0577;18346 R001.0548;21709 R001.0593;21734 R001.0549;22358 R001.0578;22437 R001.0550;18262 R001.0601;18359 R001.0555;22367 R001.0581;22454 R001.0556;22367 R001.0595;22454 R001.0557;24413 R001.0582;24437 R001.0558;24573 R001.0605;24610 R001.0607;24988 R001.0585;25026 R001.0564;25239 R001.0597;25279 R001.0565;25481 R001.0586;25539 R001.0566;24997 R001.0603;25035 R001.0571;25491 R001.0589;25549 R001.0572;25491 R001.0599;25549 R001.0573;25587 R001.0590;25606 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (52155) 33554432, degreeTerms% "04858 1;04860 -1;16753 -1;16842 -1;21709 -1;21734 -1;18254 -1;18346 -1;22358 -1;22437 -1;18262 -1;18359 -1;22367 -2;22454 -2;24413 -1;24437 -1;24573 -1;24610 -1;25239 -1;25279 -1;24988 -1;25026 -1;25481 -1;25539 -1;24997 -1;25035 -1;25491 -2;25549 -2;25587 -1;25606 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04860 R001.0608;16753 R001.0609;16842 R001.0547;18254 R001.0577;18346 R001.0548;21709 R001.0593;21734 R001.0549;22358 R001.0578;22437 R001.0550;18262 R001.0601;18359 R001.0555;22367 R001.0581;22454 R001.0556;22367 R001.0595;22454 R001.0557;24413 R001.0582;24437 R001.0558;24573 R001.0605;24610 R001.0607;24988 R001.0585;25026 R001.0564;25239 R001.0597;25279 R001.0565;25481 R001.0586;25539 R001.0566;24997 R001.0603;25035 R001.0571;25491 R001.0589;25549 R001.0572;25491 R001.0599;25549 R001.0573;25587 R001.0590;25606 R001.0574"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-383765) 67108864, degreeTerms% "04858 1;04859 -1;24140 -1;24456 -1;24563 -2;24601 -2;24987 -1;25025 -1;24573 -2;24610 -2;24988 -2;25026 -2;25239 -2;25279 -2;25481 -2;25539 -2;24997 -1;25035 -1;25491 -2;25549 -2;25587 -1;25606 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04859 P003.1074;24140 R001.0604;24456 R001.0606;24563 R001.0583;24601 R001.0560;24563 R001.0596;24601 R001.0561;24987 R001.0584;25025 R001.0562;24573 R001.0605;24610 R001.0607;24988 R001.0585;25026 R001.0564;25239 R001.0597;25279 R001.0565;25481 R001.0586;25539 R001.0566;24573 R001.0602;24610 R001.0567;25239 R001.0587;25279 R001.0568;24988 R001.0598;25026 R001.0569;25481 R001.0588;25539 R001.0570;24997 R001.0603;25035 R001.0571;25491 R001.0589;25549 R001.0572;25491 R001.0599;25549 R001.0573;25587 R001.0590;25606 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-550031) 67108864, degreeTerms% "02457 1;02460 -1;04867 -1;07313 -2;07335 -2;10083 -4;12459 -1;13163 -2;12480 -1;13245 -2;14567 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02460 P003.1073;04867 P003.1074;07313 P003.1075;07335 P003.1076;10083 P003.1077;07335 P003.1078;10083 P003.1079;12459 P003.1080;13163 P003.1081;07313 P003.1082;12480 P003.1083;10083 P003.1107;13245 P003.1085;10083 P003.1108;13245 P003.1087;13163 P003.1088;14567 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-233035) 67108864, degreeTerms% "02457 1;02458 -1;06098 -1;07313 -1;09637 -2;10083 -2;12848 -1;13163 -1;12382 -1;12480 -1;12886 -2;13245 -2;14506 -1;14567 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02458 P003.1109;06098 P003.1090;07313 P003.1075;09637 P003.1091;10083 P003.1077;09637 P003.1092;10083 P003.1079;12848 P003.1093;13163 P003.1081;12382 P003.1094;12480 P003.1083;12886 P003.1095;13245 P003.1085;12886 P003.1096;13245 P003.1087;14506 P003.1097;14567 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-141069) 16777216, degreeTerms% "02457 1;02459 -1;06173 -1;07335 -1;09637 -2;10083 -2;12352 -1;12459 -1;12848 -2;13163 -2;12886 -1;13245 -1;14506 -1;14567 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02459 P003.1098;06173 P003.1099;07335 P003.1076;09637 P003.1091;10083 P003.1077;12352 P003.1100;12459 P003.1080;12848 P003.1093;13163 P003.1081;09637 P003.1110;10083 P003.1107;12886 P003.1095;13245 P003.1085;12848 P003.1102;13163 P003.1088;14506 P003.1097;14567 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-141069) 16777216, degreeTerms% "02457 1;02459 -1;06173 -1;07335 -1;09637 -2;10083 -2;12352 -1;12459 -1;12848 -2;13163 -2;12886 -1;13245 -1;14506 -1;14567 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-233035) 67108864, degreeTerms% "02457 1;02458 -1;06098 -1;07313 -1;12382 -1;12480 -1;09637 -2;10083 -2;12886 -2;13245 -2;12848 -1;13163 -1;14506 -1;14567 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02458 P003.1109;06098 P003.1090;07313 P003.1075;09637 P003.1091;10083 P003.1077;09637 P003.1092;10083 P003.1079;12848 P003.1093;13163 P003.1081;12382 P003.1094;12480 P003.1083;12886 P003.1095;13245 P003.1085;12886 P003.1096;13245 P003.1087;14506 P003.1097;14567 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1616885) 33554432, degreeTerms% "04863 1;04867 -1;16205 -1;16836 -2;16841 -2;18347 -4;21735 -1;22438 -2;21740 -1;22453 -2;24438 -1;24457 -1;24603 -2;24609 -2;25027 -4;25280 -1;25540 -2;25287 -1;25548 -2;25607 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04867 P003.1074;16205 R001.0543;16836 R001.0544;16841 R001.0545;18347 R001.0546;16841 R001.0547;18347 R001.0548;21735 R001.0549;22438 R001.0550;16836 R001.0551;21740 R001.0552;18347 R001.0610;22453 R001.0554;18347 R001.0611;22453 R001.0556;22438 R001.0557;24438 R001.0558;24457 R001.0559;24603 R001.0560;24609 R001.0561;25027 R001.0562;24609 R001.0563;25027 R001.0564;25280 R001.0565;25540 R001.0566;24603 R001.0612;25287 R001.0568;25027 R001.0613;25548 R001.0570;25027 R001.0614;25548 R001.0572;25540 R001.0573;25607 R001.0574"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (198503) 67108864, degreeTerms% "04863 1;04865 -1;16746 -1;16836 -1;18255 -2;18347 -2;22359 -1;22438 -1;21716 -1;21740 -1;22366 -2;22453 -2;24414 -1;24438 -1;24565 -1;24603 -1;24989 -2;25027 -2;25482 -1;25540 -1;25247 -1;25287 -1;25490 -2;25548 -2;25588 -1;25607 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04865 R001.0615;16746 R001.0575;16836 R001.0544;18255 R001.0576;18347 R001.0546;18255 R001.0577;18347 R001.0548;22359 R001.0578;22438 R001.0550;21716 R001.0579;21740 R001.0552;22366 R001.0580;22453 R001.0554;22366 R001.0581;22453 R001.0556;24414 R001.0582;24438 R001.0558;24565 R001.0583;24603 R001.0560;24989 R001.0584;25027 R001.0562;24989 R001.0585;25027 R001.0564;25482 R001.0586;25540 R001.0566;25247 R001.0587;25287 R001.0568;25490 R001.0588;25548 R001.0570;25490 R001.0589;25548 R001.0572;25588 R001.0590;25607 R001.0574"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (561451) 67108864, degreeTerms% "04863 1;04866 -1;16752 -1;16841 -1;18255 -2;18347 -2;21710 -1;21735 -1;22359 -2;22438 -2;22366 -1;22453 -1;24414 -1;24438 -1;24571 -1;24609 -1;24989 -2;25027 -2;25240 -1;25280 -1;25482 -2;25540 -2;25490 -1;25548 -1;25588 -1;25607 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04866 R001.0591;16752 R001.0592;16841 R001.0545;18255 R001.0576;18347 R001.0546;21710 R001.0593;21735 R001.0549;22359 R001.0578;22438 R001.0550;18255 R001.0616;18347 R001.0610;22366 R001.0580;22453 R001.0554;22359 R001.0595;22438 R001.0557;24414 R001.0582;24438 R001.0558;24571 R001.0596;24609 R001.0561;24989 R001.0584;25027 R001.0562;25240 R001.0597;25280 R001.0565;25482 R001.0586;25540 R001.0566;24989 R001.0617;25027 R001.0613;25490 R001.0588;25548 R001.0570;25482 R001.0599;25540 R001.0573;25588 R001.0590;25607 R001.0574"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (561451) 67108864, degreeTerms% "04863 1;04866 -1;16752 -1;16841 -1;18255 -2;18347 -2;21710 -1;21735 -1;22359 -2;22438 -2;22366 -1;22453 -1;24414 -1;24438 -1;24571 -1;24609 -1;24989 -2;25027 -2;25240 -1;25280 -1;25482 -2;25540 -2;25490 -1;25548 -1;25588 -1;25607 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (198503) 67108864, degreeTerms% "04863 1;04865 -1;16746 -1;16836 -1;21716 -1;21740 -1;18255 -2;18347 -2;22366 -2;22453 -2;22359 -1;22438 -1;24414 -1;24438 -1;24565 -1;24603 -1;25247 -1;25287 -1;24989 -2;25027 -2;25490 -2;25548 -2;25482 -1;25540 -1;25588 -1;25607 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04865 R001.0615;16746 R001.0575;16836 R001.0544;18255 R001.0576;18347 R001.0546;18255 R001.0577;18347 R001.0548;22359 R001.0578;22438 R001.0550;21716 R001.0579;21740 R001.0552;22366 R001.0580;22453 R001.0554;22366 R001.0581;22453 R001.0556;24414 R001.0582;24438 R001.0558;24565 R001.0583;24603 R001.0560;24989 R001.0584;25027 R001.0562;24989 R001.0585;25027 R001.0564;25482 R001.0586;25540 R001.0566;25247 R001.0587;25287 R001.0568;25490 R001.0588;25548 R001.0570;25490 R001.0589;25548 R001.0572;25588 R001.0590;25607 R001.0574"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-837081) 67108864, degreeTerms% "04863 1;04864 -1;24141 -1;24457 -1;24565 -2;24603 -2;24571 -2;24609 -2;24989 -4;25027 -4;25240 -1;25280 -1;25482 -2;25540 -2;25247 -1;25287 -1;25490 -2;25548 -2;25588 -1;25607 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04864 P003.1074;24141 R001.0604;24457 R001.0559;24565 R001.0583;24603 R001.0560;24571 R001.0596;24609 R001.0561;24989 R001.0584;25027 R001.0562;24571 R001.0605;24609 R001.0563;24989 R001.0585;25027 R001.0564;25240 R001.0597;25280 R001.0565;25482 R001.0586;25540 R001.0566;24565 R001.0602;24603 R001.0612;25247 R001.0587;25287 R001.0568;24989 R001.0617;25027 R001.0613;25490 R001.0588;25548 R001.0570;24989 R001.0618;25027 R001.0614;25490 R001.0589;25548 R001.0572;25482 R001.0599;25540 R001.0573;25588 R001.0590;25607 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-35585) 67108864, degreeTerms% "04868 1;04873 -1;16206 -1;16837 -1;16843 -2;18348 -2;21736 -1;22439 -1;16848 -1;21741 -1;18360 -2;22455 -2;22462 -1;24439 -1;24456 -1;24602 -1;24610 -2;25028 -2;25281 -1;25541 -1;24615 -1;25288 -1;25036 -2;25550 -2;25558 -1;25608 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04873 P003.1074;16206 R001.0543;16837 R001.0544;16843 R001.0545;18348 R001.0546;16843 R001.0547;18348 R001.0548;21736 R001.0549;22439 R001.0550;16848 R001.0551;21741 R001.0552;18360 R001.0553;22455 R001.0554;18360 R001.0555;22455 R001.0556;22462 R001.0557;24439 R001.0558;24456 R001.0619;24602 R001.0560;24610 R001.0561;25028 R001.0562;24610 R001.0563;25028 R001.0564;25281 R001.0565;25541 R001.0566;24615 R001.0612;25288 R001.0568;25036 R001.0569;25550 R001.0570;25036 R001.0571;25550 R001.0572;25558 R001.0573;25608 R001.0574"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-266899) 67108864, degreeTerms% "04868 1;04872 -1;16747 -1;16837 -1;18256 -2;18348 -2;22360 -1;22439 -1;21717 -1;21741 -1;22368 -2;22455 -2;24415 -1;24439 -1;24564 -1;24602 -1;24990 -2;25028 -2;25483 -1;25541 -1;25248 -1;25288 -1;25492 -2;25550 -2;25589 -1;25608 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04872 P003.1074;16747 R001.0575;16837 R001.0544;18256 R001.0576;18348 R001.0546;18256 R001.0577;18348 R001.0548;22360 R001.0578;22439 R001.0550;21717 R001.0579;21741 R001.0552;22368 R001.0580;22455 R001.0554;22368 R001.0581;22455 R001.0556;24415 R001.0582;24439 R001.0558;24564 R001.0583;24602 R001.0560;24990 R001.0584;25028 R001.0562;24990 R001.0585;25028 R001.0564;25483 R001.0586;25541 R001.0566;25248 R001.0587;25288 R001.0568;25492 R001.0588;25550 R001.0570;25492 R001.0589;25550 R001.0572;25589 R001.0590;25608 R001.0574"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (18959) 1048576, degreeTerms% "04868 1;04871 -1;16754 -1;16843 -1;18256 -1;18348 -1;21711 -1;21736 -1;22360 -1;22439 -1;18263 -1;18360 -1;22368 -1;22455 -1;22375 -1;22462 -1;24415 -1;24439 -1;24572 -1;24610 -1;24990 -1;25028 -1;25241 -1;25281 -1;25483 -1;25541 -1;24998 -1;25036 -1;25492 -1;25550 -1;25500 -1;25558 -1;25589 -1;25608 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04871 R001.0591;16754 R001.0592;16843 R001.0545;18256 R001.0576;18348 R001.0546;21711 R001.0593;21736 R001.0549;22360 R001.0578;22439 R001.0550;18263 R001.0594;18360 R001.0553;22368 R001.0580;22455 R001.0554;22375 R001.0595;22462 R001.0557;24415 R001.0582;24439 R001.0558;24572 R001.0596;24610 R001.0561;24990 R001.0584;25028 R001.0562;25241 R001.0597;25281 R001.0565;25483 R001.0586;25541 R001.0566;24998 R001.0598;25036 R001.0569;25492 R001.0588;25550 R001.0570;25500 R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (18959) 1048576, degreeTerms% "04868 1;04871 -1;16754 -1;16843 -1;18256 -1;18348 -1;21711 -1;21736 -1;22360 -1;22439 -1;18263 -1;18360 -1;22368 -1;22455 -1;22375 -1;22462 -1;24415 -1;24439 -1;24572 -1;24610 -1;24990 -1;25028 -1;25241 -1;25281 -1;25483 -1;25541 -1;24998 -1;25036 -1;25492 -1;25550 -1;25500 -1;25558 -1;25589 -1;25608 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04871 R001.0591;16754 R001.0592;16843 R001.0545;18256 R001.0576;18348 R001.0546;21711 R001.0593;21736 R001.0549;22360 R001.0578;22439 R001.0550;18263 R001.0594;18360 R001.0553;22368 R001.0580;22455 R001.0554;22375 R001.0595;22462 R001.0557;24415 R001.0582;24439 R001.0558;24572 R001.0596;24610 R001.0561;24990 R001.0584;25028 R001.0562;25241 R001.0597;25281 R001.0565;25483 R001.0586;25541 R001.0566;24998 R001.0598;25036 R001.0569;25492 R001.0588;25550 R001.0570;25500 R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-640629) 33554432, degreeTerms% "04868 1;04870 -1;16759 -1;16848 -1;21717 -1;21741 -1;18263 -2;18360 -2;22368 -2;22455 -2;22375 -1;22462 -1;24415 -1;24439 -1;24579 -1;24615 -1;25248 -1;25288 -1;24998 -2;25036 -2;25492 -2;25550 -2;25500 -1;25558 -1;25589 -1;25608 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04870 P003.1074;16759 R001.0600;16848 R001.0551;21717 R001.0579;21741 R001.0552;18263 R001.0594;18360 R001.0553;22368 R001.0580;22455 R001.0554;18263 R001.0601;18360 R001.0555;22368 R001.0581;22455 R001.0556;22375 R001.0595;22462 R001.0557;24415 R001.0582;24439 R001.0558;24579 R001.0602;24615 R001.0612;25248 R001.0587;25288 R001.0568;24998 R001.0598;25036 R001.0569;25492 R001.0588;25550 R001.0570;24998 R001.0603;25036 R001.0571;25492 R001.0589;25550 R001.0572;25500 R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-121827) 33554432, degreeTerms% "04868 1;04869 -1;24134 -1;24456 -1;24564 -1;24602 -1;24572 -2;24610 -2;24990 -2;25028 -2;25241 -1;25281 -1;25483 -1;25541 -1;24579 -1;24615 -1;25248 -1;25288 -1;24998 -2;25036 -2;25492 -2;25550 -2;25500 -1;25558 -1;25589 -1;25608 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04869 P003.1074;24134 R001.0604;24456 R001.0619;24564 R001.0583;24602 R001.0560;24572 R001.0596;24610 R001.0561;24990 R001.0584;25028 R001.0562;24572 R001.0605;24610 R001.0563;24990 R001.0585;25028 R001.0564;25241 R001.0597;25281 R001.0565;25483 R001.0586;25541 R001.0566;24579 R001.0602;24615 R001.0612;25248 R001.0587;25288 R001.0568;24998 R001.0598;25036 R001.0569;25492 R001.0588;25550 R001.0570;24998 R001.0603;25036 R001.0571;25492 R001.0589;25550 R001.0572;25500 R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-164919) 33554432, degreeTerms% "02472 1;02476 -1;04879 -1;07319 -1;07355 -2;10097 -2;12464 -1;13175 -1;07372 -1;12491 -1;10177 -2;13287 -2;13305 -1;14586 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02476 P003.1073;04879 P003.1074;07319 P003.1075;07355 P003.1076;10097 P003.1077;07355 P003.1078;10097 P003.1079;12464 P003.1080;13175 P003.1081;07372 P003.1082;12491 P003.1083;10177 P003.1084;13287 P003.1085;10177 P003.1086;13287 P003.1087;13305 P003.1088;14586 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-419271) 33554432, degreeTerms% "02472 1;02475 -1;06079 -1;07319 -1;09651 -2;10097 -2;12860 -1;13175 -1;12394 -1;12491 -1;12928 -2;13287 -2;14525 -1;14586 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02475 P003.1073;06079 P003.1090;07319 P003.1075;09651 P003.1091;10097 P003.1077;09651 P003.1092;10097 P003.1079;12860 P003.1093;13175 P003.1081;12394 P003.1094;12491 P003.1083;12928 P003.1095;13287 P003.1085;12928 P003.1096;13287 P003.1087;14525 P003.1097;14586 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1061331) 67108864, degreeTerms% "02472 1;02474 -1;06187 -1;07355 -1;09651 -1;10097 -1;12358 -1;12464 -1;12860 -1;13175 -1;09705 -1;10177 -1;12928 -1;13287 -1;12946 -1;13305 -1;14525 -1;14586 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02474 P003.1098;06187 P003.1099;07355 P003.1076;09651 P003.1091;10097 P003.1077;12358 P003.1100;12464 P003.1080;12860 P003.1093;13175 P003.1081;09705 P003.1101;10177 P003.1084;12928 P003.1095;13287 P003.1085;12946 P003.1102;13305 P003.1088;14525 P003.1097;14586 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1061331) 67108864, degreeTerms% "02472 1;02474 -1;06187 -1;07355 -1;09651 -1;10097 -1;12358 -1;12464 -1;12860 -1;13175 -1;09705 -1;10177 -1;12928 -1;13287 -1;12946 -1;13305 -1;14525 -1;14586 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-647011) 67108864, degreeTerms% "02472 1;02473 -1;06129 -1;07372 -1;12394 -1;12491 -1;09705 -2;10177 -2;12928 -2;13287 -2;12946 -1;13305 -1;14525 -1;14586 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02473 P003.1073;06129 P003.1103;07372 P003.1082;12394 P003.1094;12491 P003.1083;09705 P003.1101;10177 P003.1084;12928 P003.1095;13287 P003.1085;09705 P003.1104;10177 P003.1086;12928 P003.1096;13287 P003.1087;12946 P003.1102;13305 P003.1088;14525 P003.1097;14586 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1214313) 67108864, degreeTerms% "04874 1;04879 -1;16207 -1;16838 -1;16845 -2;18350 -2;21737 -1;22441 -1;16849 -1;21743 -1;18364 -2;22460 -2;22464 -1;24443 -1;24458 -1;24605 -1;24613 -2;25032 -2;25284 -1;25545 -1;24618 -1;25293 -1;25041 -2;25556 -2;25562 -1;25613 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04879 P003.1074;16207 R001.0543;16838 R001.0544;16845 R001.0545;18350 R001.0546;16845 R001.0547;18350 R001.0548;21737 R001.0549;22441 R001.0550;16849 R001.0551;21743 R001.0552;18364 R001.0553;22460 R001.0554;18364 R001.0555;22460 R001.0556;22464 R001.0557;24443 R001.0558;24458 R001.0559;24605 R001.0560;24613 R001.0561;25032 R001.0562;24613 R001.0563;25032 R001.0564;25284 R001.0565;25545 R001.0566;24618 R001.0567;25293 R001.0568;25041 R001.0569;25556 R001.0570;25041 R001.0571;25556 R001.0572;25562 R001.0573;25613 R001.0574"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (52991) 33554432, degreeTerms% "04874 1;04878 -1;16748 -1;16838 -1;18258 -2;18350 -2;22362 -1;22441 -1;21719 -1;21743 -1;22373 -2;22460 -2;24419 -1;24443 -1;24567 -1;24605 -1;24994 -2;25032 -2;25487 -1;25545 -1;25253 -1;25293 -1;25498 -2;25556 -2;25594 -1;25613 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04878 P003.1074;16748 R001.0575;16838 R001.0544;18258 R001.0576;18350 R001.0546;18258 R001.0577;18350 R001.0548;22362 R001.0578;22441 R001.0550;21719 R001.0579;21743 R001.0552;22373 R001.0580;22460 R001.0554;22373 R001.0581;22460 R001.0556;24419 R001.0582;24443 R001.0558;24567 R001.0583;24605 R001.0560;24994 R001.0584;25032 R001.0562;24994 R001.0585;25032 R001.0564;25487 R001.0586;25545 R001.0566;25253 R001.0587;25293 R001.0568;25498 R001.0588;25556 R001.0570;25498 R001.0589;25556 R001.0572;25594 R001.0590;25613 R001.0574"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (265991) 67108864, degreeTerms% "04874 1;04877 -1;16757 -1;16845 -1;18258 -1;18350 -1;21712 -1;21737 -1;22362 -1;22441 -1;18267 -1;18364 -1;22373 -1;22460 -1;22377 -1;22464 -1;24419 -1;24443 -1;24577 -1;24613 -1;24994 -1;25032 -1;25244 -1;25284 -1;25487 -1;25545 -1;25003 -1;25041 -1;25498 -1;25556 -1;25504 -1;25562 -1;25594 -1;25613 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04877 R001.0591;16757 R001.0592;16845 R001.0545;18258 R001.0576;18350 R001.0546;21712 R001.0593;21737 R001.0549;22362 R001.0578;22441 R001.0550;18267 R001.0594;18364 R001.0553;22373 R001.0580;22460 R001.0554;22377 R001.0595;22464 R001.0557;24419 R001.0582;24443 R001.0558;24577 R001.0596;24613 R001.0561;24994 R001.0584;25032 R001.0562;25244 R001.0597;25284 R001.0565;25487 R001.0586;25545 R001.0566;25003 R001.0598;25041 R001.0569;25498 R001.0588;25556 R001.0570;25504 R001.0599;25562 R001.0573;25594 R001.0590;25613 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (265991) 67108864, degreeTerms% "04874 1;04877 -1;16757 -1;16845 -1;18258 -1;18350 -1;21712 -1;21737 -1;22362 -1;22441 -1;18267 -1;18364 -1;22373 -1;22460 -1;22377 -1;22464 -1;24419 -1;24443 -1;24577 -1;24613 -1;24994 -1;25032 -1;25244 -1;25284 -1;25487 -1;25545 -1;25003 -1;25041 -1;25498 -1;25556 -1;25504 -1;25562 -1;25594 -1;25613 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-67259) 33554432, degreeTerms% "04874 1;04876 -1;16760 -1;16849 -1;21719 -1;21743 -1;18267 -2;18364 -2;22373 -2;22460 -2;22377 -1;22464 -1;24419 -1;24443 -1;24586 -1;24618 -1;25253 -1;25293 -1;25003 -2;25041 -2;25498 -2;25556 -2;25504 -1;25562 -1;25594 -1;25613 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04876 P003.1074;16760 R001.0600;16849 R001.0551;21719 R001.0579;21743 R001.0552;18267 R001.0594;18364 R001.0553;22373 R001.0580;22460 R001.0554;18267 R001.0601;18364 R001.0555;22373 R001.0581;22460 R001.0556;22377 R001.0595;22464 R001.0557;24419 R001.0582;24443 R001.0558;24586 R001.0602;24618 R001.0567;25253 R001.0587;25293 R001.0568;25003 R001.0598;25041 R001.0569;25498 R001.0588;25556 R001.0570;25003 R001.0603;25041 R001.0571;25498 R001.0589;25556 R001.0572;25504 R001.0599;25562 R001.0573;25594 R001.0590;25613 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-88163) 67108864, degreeTerms% "04874 1;04875 -1;24142 -1;24458 -1;24567 -1;24605 -1;24577 -2;24613 -2;24994 -2;25032 -2;25244 -1;25284 -1;25487 -1;25545 -1;24586 -1;24618 -1;25253 -1;25293 -1;25003 -2;25041 -2;25498 -2;25556 -2;25504 -1;25562 -1;25594 -1;25613 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04875 P003.1074;24142 R001.0604;24458 R001.0559;24567 R001.0583;24605 R001.0560;24577 R001.0596;24613 R001.0561;24994 R001.0584;25032 R001.0562;24577 R001.0605;24613 R001.0563;24994 R001.0585;25032 R001.0564;25244 R001.0597;25284 R001.0565;25487 R001.0586;25545 R001.0566;24586 R001.0602;24618 R001.0567;25253 R001.0587;25293 R001.0568;25003 R001.0598;25041 R001.0569;25498 R001.0588;25556 R001.0570;25003 R001.0603;25041 R001.0571;25498 R001.0589;25556 R001.0572;25504 R001.0599;25562 R001.0573;25594 R001.0590;25613 R001.0574"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1060695) 67108864, degreeTerms% "02488 1;02492 -1;04885 -1;07324 -1;07349 -2;10111 -2;12470 -1;13188 -1;07384 -1;12485 -1;10163 -2;13266 -2;13318 -1;14592 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02492 P003.1073;04885 P003.1074;07324 P003.1075;07349 P003.1076;10111 P003.1077;07349 P003.1078;10111 P003.1079;12470 P003.1080;13188 P003.1081;07384 P003.1082;12485 P003.1083;10163 P003.1084;13266 P003.1085;10163 P003.1086;13266 P003.1087;13318 P003.1088;14592 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2242431) 67108864, degreeTerms% "02488 1;02491 -1;06104 -1;07324 -1;09665 -2;10111 -2;12873 -1;13188 -1;12388 -1;12485 -1;12907 -2;13266 -2;14531 -1;14592 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02491 P003.1073;06104 P003.1090;07324 P003.1075;09665 P003.1091;10111 P003.1077;09665 P003.1092;10111 P003.1079;12873 P003.1093;13188 P003.1081;12388 P003.1094;12485 P003.1083;12907 P003.1095;13266 P003.1085;12907 P003.1096;13266 P003.1087;14531 P003.1097;14592 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04336
end
