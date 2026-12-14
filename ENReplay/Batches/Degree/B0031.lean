module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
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
public import EN.Certificate.ReplayMin.Minimum2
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
public import ENReplay.Keys.P000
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
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00252 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3946371) 67108864, degreeTerms% "00252 1;00261 -1;00844 -1;01926 -1;01261 -1;02186 -1;01390 -1;02753 -1;02183 -1;03078 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00261 P001.0451;00844 P001.0452;01261 P001.0453;01390 P001.0454;02183 P001.0455;01926 P001.0456;02186 P001.0457;02753 P001.0458;03078 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00252 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5706043) 67108864, degreeTerms% "00252 1;00255 -1;01057 -1;02550 -1;01919 -1;02760 -1;01390 -1;02753 -1;02183 -1;03078 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00255 P001.0464;01057 P001.0475;01390 P001.0454;01919 P001.0461;02183 P001.0455;02550 P001.0476;02753 P001.0458;02760 P001.0463;03078 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5996245) 33554432, degreeTerms% "01067 1;01072 -1;03921 -1;04244 -1;05100 -1;05856 -1;05434 -1;06283 -1;08273 -1;08760 -1;06016 -1;06324 -1;08587 -1;08793 -1;09566 -1;09730 -1;10007 -1;10202 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01072 P001.0608;03921 P001.0609;04244 P001.0610;05100 P001.0611;05856 P001.0612;05434 P001.0613;06283 P001.0614;08273 P001.0615;08760 P001.0616;06016 P001.0617;06324 P001.0618;08587 P001.0619;08793 P001.0620;09566 P001.0621;09730 P001.0622;10007 P001.0623;10202 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6775121) 67108864, degreeTerms% "01067 1;01071 -1;03940 -1;04244 -1;05155 -1;05856 -1;05986 -1;06283 -1;08569 -1;08760 -1;05464 -1;06324 -1;08286 -1;08793 -1;09597 -1;09730 -1;10020 -1;10202 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01071 P001.0608;03940 P001.0625;04244 P001.0610;05155 P001.0626;05856 P001.0612;05986 P001.0627;06283 P001.0614;08569 P001.0628;08760 P001.0616;05464 P001.0629;06324 P001.0618;08286 P001.0630;08793 P001.0620;09597 P002.0642;09730 P001.0622;10020 P001.0632;10202 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (46197) 8388608, degreeTerms% "01067 1;01070 -1;04725 -1;05100 -1;05155 -1;05856 -1;07028 -1;08273 -1;08569 -1;08760 -1;07066 -1;08587 -1;08286 -1;08793 -1;09776 -1;10007 -1;10020 -1;10202 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01070 P001.0608;04725 P001.0633;05100 P001.0611;05155 P001.0626;05856 P001.0612;07028 P001.0634;08273 P001.0615;08569 P001.0628;08760 P001.0616;07066 P001.0635;08587 P001.0619;08286 P001.0630;08793 P001.0620;09776 P001.0636;10007 P001.0623;10020 P001.0632;10202 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1114899) 67108864, degreeTerms% "01067 1;01069 -1;04953 -1;05434 -1;05986 -1;06283 -1;07028 -1;08273 -1;08569 -1;08760 -1;09506 -1;09566 -1;09597 -1;09730 -1;09776 -1;10007 -1;10020 -1;10202 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01069 P001.0608;04953 P002.0649;05434 P001.0613;05986 P001.0627;06283 P001.0614;07028 P001.0634;08273 P001.0615;08569 P001.0628;08760 P001.0616;09506 P001.0638;09566 P001.0621;09597 P002.0642;09730 P001.0622;09776 P001.0636;10007 P001.0623;10020 P001.0632;10202 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7075631) 33554432, degreeTerms% "01067 1;01068 -1;04983 -1;06016 -1;05464 -1;06324 -1;07066 -1;08587 -1;08286 -1;08793 -1;09506 -1;09566 -1;09597 -1;09730 -1;09776 -1;10007 -1;10020 -1;10202 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01068 P001.0608;04983 P001.0639;06016 P001.0617;05464 P001.0629;06324 P001.0618;07066 P001.0635;08587 P001.0619;08286 P001.0630;08793 P001.0620;09506 P001.0638;09566 P001.0621;09597 P002.0642;09730 P001.0622;09776 P001.0636;10007 P001.0623;10020 P001.0632;10202 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (386519) 33554432, degreeTerms% "03916 1;03921 -1;15967 -1;16037 -1;16286 -1;16471 -1;16336 -1;16560 -1;17685 -1;17800 -1;16732 -2;16952 -2;18131 -2;18526 -2;18229 -2;18648 -2;19069 -2;19568 -2;19389 -1;19451 -1;20023 -1;20095 -1;20125 -1;20197 -1;20267 -1;20354 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03921 P001.0609;15967 P004.1532;16037 P004.1533;16286 P004.1534;16471 P004.1535;16336 P004.1536;16560 P004.1537;17685 P004.1538;17800 P004.1539;16732 P004.1540;16952 P004.1541;18131 P004.1542;18526 P004.1543;18229 P004.1544;18648 P004.1545;19069 P004.1546;19568 P004.1547;16732 P004.1548;16952 P004.1549;18131 P004.1550;18526 P004.1551;18229 P004.1552;18648 P004.1553;19069 P004.1554;19568 P004.1555;19389 P004.1556;19451 P004.1557;20023 P004.1558;20095 P004.1559;20125 P004.1560;20197 P004.1561;20267 P004.1562;20354 P004.1563"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (5351323) 67108864, degreeTerms% "03916 1;03920 -1;16018 -1;16037 -1;16419 -1;16471 -1;16512 -1;16560 -1;17771 -1;17800 -1;16906 -2;16952 -2;18436 -2;18526 -2;18618 -2;18648 -2;19513 -2;19568 -2;18975 -1;19451 -1;20056 -1;20095 -1;20158 -1;20197 -1;20306 -1;20354 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03920 P001.0609;16018 P004.1564;16037 P004.1533;16419 P004.1565;16471 P004.1535;16512 P004.1566;16560 P004.1537;17771 P004.1567;17800 P004.1539;16906 P004.1568;16952 P004.1541;18436 P004.1569;18526 P004.1543;18618 P004.1570;18648 P004.1545;19513 P004.1571;19568 P004.1547;16906 P004.1572;16952 P004.1549;18436 P004.1573;18526 P004.1551;18618 P004.1574;18648 P004.1553;19513 P004.1575;19568 P004.1555;18975 P004.1576;19451 P004.1557;20056 P004.1577;20095 P004.1559;20158 P004.1578;20197 P004.1561;20306 P004.1579;20354 P004.1563"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1890815) 67108864, degreeTerms% "03916 1;03919 -1;16218 -1;16286 -1;16419 -1;16471 -1;17656 -1;17685 -1;17771 -1;17800 -1;18059 -2;18131 -2;18436 -2;18526 -2;19024 -2;19069 -2;19513 -2;19568 -2;20003 -1;20023 -1;20056 -1;20095 -1;20228 -1;20267 -1;20306 -1;20354 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03919 P001.0609;16218 P004.1580;16286 P004.1534;16419 P004.1565;16471 P004.1535;17656 P004.1581;17685 P004.1538;17771 P004.1567;17800 P004.1539;18059 P004.1582;18131 P004.1542;18436 P004.1569;18526 P004.1543;19024 P004.1583;19069 P004.1546;19513 P004.1571;19568 P004.1547;18059 P004.1584;18131 P004.1550;18436 P004.1573;18526 P004.1551;19024 P004.1585;19069 P004.1554;19513 P004.1575;19568 P004.1555;20003 P004.1586;20023 P004.1558;20056 P004.1577;20095 P004.1559;20228 P004.1587;20267 P004.1562;20306 P004.1579;20354 P004.1563"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1777571) 33554432, degreeTerms% "03916 1;03918 -1;16246 -1;16336 -1;16512 -1;16560 -1;17656 -1;17685 -1;17771 -1;17800 -1;18205 -2;18229 -2;18618 -2;18648 -2;19024 -2;19069 -2;19513 -2;19568 -2;20107 -1;20125 -1;20158 -1;20197 -1;20228 -1;20267 -1;20306 -1;20354 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03918 P001.0609;16246 P004.1588;16336 P004.1536;16512 P004.1566;16560 P004.1537;17656 P004.1581;17685 P004.1538;17771 P004.1567;17800 P004.1539;18205 P004.1589;18229 P004.1544;18618 P004.1570;18648 P004.1545;19024 P004.1583;19069 P004.1546;19513 P004.1571;19568 P004.1547;18205 P004.1590;18229 P004.1552;18618 P004.1574;18648 P004.1553;19024 P004.1585;19069 P004.1554;19513 P004.1575;19568 P004.1555;20107 P004.1591;20125 P004.1560;20158 P004.1578;20197 P004.1561;20228 P004.1587;20267 P004.1562;20306 P004.1579;20354 P004.1563"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-359071) 67108864, degreeTerms% "03916 1;03917 -1;16682 -1;16732 -1;16906 -1;16952 -1;18059 -1;18131 -1;18436 -1;18526 -1;18205 -1;18229 -1;18618 -1;18648 -1;19024 -1;19069 -1;19513 -1;19568 -1;18927 -1;19389 -1;18975 -1;19451 -1;20003 -1;20023 -1;20056 -1;20095 -1;20107 -1;20125 -1;20158 -1;20197 -1;20228 -1;20267 -1;20306 -1;20354 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03917 P004.1592;16682 P004.1593;16732 P004.1540;16906 P004.1568;16952 P004.1541;18059 P004.1582;18131 P004.1542;18436 P004.1569;18526 P004.1543;18205 P004.1589;18229 P004.1544;18618 P004.1570;18648 P004.1545;19024 P004.1583;19069 P004.1546;19513 P004.1571;19568 P004.1547;18927 P004.1594;19389 P004.1556;18975 P004.1576;19451 P004.1557;20003 P004.1586;20023 P004.1558;20056 P004.1577;20095 P004.1559;20107 P004.1591;20125 P004.1560;20158 P004.1578;20197 P004.1561;20228 P004.1587;20267 P004.1562;20306 P004.1579;20354 P004.1563"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-359071) 67108864, degreeTerms% "03916 1;03917 -1;16682 -1;16732 -1;16906 -1;16952 -1;18059 -1;18131 -1;18436 -1;18526 -1;18205 -1;18229 -1;18618 -1;18648 -1;19024 -1;19069 -1;19513 -1;19568 -1;18927 -1;19389 -1;18975 -1;19451 -1;20003 -1;20023 -1;20056 -1;20095 -1;20107 -1;20125 -1;20158 -1;20197 -1;20228 -1;20267 -1;20306 -1;20354 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1387853) 8388608, degreeTerms% "00002 1;00003 -1;00037 -1;00078 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00003 P001.0469;00037 P001.0470;00078 P001.0443"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3070777) 33554432, degreeTerms% "00002 1;00007 -1;00021 -1;00078 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00007 P001.0469;00021 P001.0442;00078 P001.0443"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12285) 33554432, degreeTerms% "00028 1;00038 -1;00127 -1;00414 -1;00290 -1;00596 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00038 P001.0442;00127 P001.0471;00290 P001.0445;00414 P001.0472;00596 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3524545) 67108864, degreeTerms% "00028 1;00029 -1;00241 -1;00414 -1;00482 -1;00596 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00029 P001.0442;00241 P001.0450;00414 P001.0472;00482 P001.0582;00596 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1373923) 16777216, degreeTerms% "00028 1;00032 -1;00170 -1;00290 -1;00482 -1;00596 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00032 P001.0442;00170 P001.0583;00290 P001.0445;00482 P001.0582;00596 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-450069) 67108864, degreeTerms% "00238 1;00247 -1;00820 -1;01386 -1;01255 -1;02162 -1;01965 -1;02735 -1;02250 -1;03067 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00247 P001.0464;00820 P001.0452;01255 P001.0453;01386 P001.0454;02162 P001.0455;01965 P001.0456;02250 P001.0457;02735 P001.0458;03067 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (48311) 2097152, degreeTerms% "00238 1;00240 -1;01092 -1;01386 -1;01914 -1;02162 -1;02523 -1;02735 -1;02776 -1;03067 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00240 P001.0464;01092 P001.0460;01386 P001.0454;01914 P002.0640;02162 P001.0455;02523 P001.0473;02735 P001.0458;02776 P001.0463;03067 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6122941) 67108864, degreeTerms% "00238 1;00243 -1;00868 -1;01255 -1;01914 -1;02162 -1;01416 -1;02250 -1;02776 -1;03067 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00243 P001.0464;00868 P002.0641;01255 P001.0453;01914 P002.0640;02162 P001.0455;01416 P001.0466;02250 P001.0457;02776 P001.0463;03067 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (3356155) 33554432, degreeTerms% "00238 1;00239 -1;01005 -1;01965 -1;02523 -1;02735 -1;01416 -1;02250 -1;02776 -1;03067 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00239 P001.0464;01005 P001.0474;01965 P001.0456;01416 P001.0466;02250 P001.0457;02523 P001.0473;02735 P001.0458;02776 P001.0463;03067 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-749171) 8388608, degreeTerms% "01088 1;01093 -1;03928 -1;04250 -1;05149 -1;05869 -1;05453 -1;06304 -1;08278 -1;08767 -1;06029 -1;06366 -1;08648 -1;08905 -1;09580 -1;09737 -1;10014 -1;10209 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01093 P001.0608;03928 P001.0609;04250 P001.0610;05149 P001.0611;05869 P001.0612;05453 P002.0646;06304 P001.0614;08278 P001.0615;08767 P001.0616;06029 P001.0617;06366 P001.0618;08648 P001.0619;08905 P001.0620;09580 P001.0621;09737 P001.0622;10014 P001.0623;10209 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1319661) 33554432, degreeTerms% "01088 1;01092 -1;03965 -1;04250 -1;05197 -1;05869 -1;06004 -1;06304 -1;08575 -1;08767 -1;05469 -1;06366 -1;08334 -1;08905 -1;09604 -1;09737 -1;10048 -1;10209 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01092 P001.0608;03965 P001.0625;04250 P001.0610;05197 P001.0626;05869 P001.0612;06004 P001.0627;06304 P001.0614;08575 P001.0628;08767 P001.0616;05469 P004.1599;06366 P001.0618;08334 P001.0630;08905 P001.0620;09604 P002.0642;09737 P001.0622;10048 P001.0632;10209 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1294921) 33554432, degreeTerms% "01088 1;01091 -1;04744 -1;05149 -1;05197 -1;05869 -1;07094 -1;08278 -1;08575 -1;08767 -1;07073 -1;08648 -1;08334 -1;08905 -1;09793 -1;10014 -1;10048 -1;10209 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01091 P001.0608;04744 P001.0633;05149 P001.0611;05197 P001.0626;05869 P001.0612;07094 P001.0634;08278 P001.0615;08575 P001.0628;08767 P001.0616;07073 P001.0635;08648 P001.0619;08334 P001.0630;08905 P001.0620;09793 P005.1600;10014 P001.0623;10048 P001.0632;10209 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2616107) 67108864, degreeTerms% "01088 1;01090 -1;04974 -1;05453 -1;06004 -1;06304 -1;07094 -1;08278 -1;08575 -1;08767 -1;09494 -1;09580 -1;09604 -1;09737 -1;09793 -1;10014 -1;10048 -1;10209 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01090 P001.0608;04974 P001.0637;05453 P002.0646;06004 P001.0627;06304 P001.0614;07094 P001.0634;08278 P001.0615;08575 P001.0628;08767 P001.0616;09494 P002.0648;09580 P001.0621;09604 P002.0642;09737 P001.0622;09793 P005.1600;10014 P001.0623;10048 P001.0632;10209 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2060989) 33554432, degreeTerms% "01088 1;01089 -1;04939 -1;06029 -1;05469 -1;06366 -1;07073 -1;08648 -1;08334 -1;08905 -1;09494 -1;09580 -1;09604 -1;09737 -1;09793 -1;10014 -1;10048 -1;10209 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01089 P001.0608;04939 P002.0644;06029 P001.0617;05469 P004.1599;06366 P001.0618;07073 P001.0635;08648 P001.0619;08334 P001.0630;08905 P001.0620;09494 P002.0648;09580 P001.0621;09604 P002.0642;09737 P001.0622;09793 P005.1600;10014 P001.0623;10048 P001.0632;10209 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2216971) 33554432, degreeTerms% "00027 1;00037 -1;00126 -1;00289 -1;00411 -1;00595 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00037 P001.0442;00126 P001.0448;00289 P001.0445;00411 P001.0449;00595 P001.0447"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2741103) 67108864, degreeTerms% "00027 1;00031 -1;00167 -1;00289 -1;00474 -1;00595 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00031 P001.0442;00167 P001.0583;00289 P001.0445;00474 P001.0582;00595 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6878987) 67108864, degreeTerms% "00027 1;00028 -1;00235 -1;00411 -1;00474 -1;00595 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00028 P001.0442;00235 P001.0450;00411 P001.0449;00474 P001.0582;00595 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-537153) 33554432, degreeTerms% "00114 1;00127 -1;00727 -1;00947 -1;00877 -1;01523 -1;00942 -1;01623 -1;01521 -1;01776 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00127 P001.0448;00727 P001.0584;00877 P001.0585;00942 P001.0586;01521 P001.0587;00947 P001.0588;01523 P001.0589;01623 P001.0590;01776 P001.0591"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3909287) 67108864, degreeTerms% "00114 1;00115 -1;00812 -1;00947 -1;01275 -1;01523 -1;01375 -1;01623 -1;01695 -1;01776 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00115 P001.0448;00812 P001.0592;00947 P001.0588;01275 P001.0593;01523 P001.0589;01375 P001.0594;01623 P001.0590;01695 P001.0595;01776 P001.0591"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (7053) 262144, degreeTerms% "00114 1;00120 -1;00750 -1;00877 -1;01275 -1;01523 -1;01273 -1;01521 -1;01695 -1;01776 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00120 P001.0448;00750 P001.0596;00877 P001.0585;01273 P001.0597;01521 P001.0587;01275 P001.0593;01523 P001.0589;01695 P001.0595;01776 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-232603) 8388608, degreeTerms% "00114 1;00117 -1;00803 -1;00942 -1;01375 -1;01623 -1;01273 -1;01521 -1;01695 -1;01776 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00117 P001.0448;00803 P001.0598;00942 P001.0586;01273 P001.0597;01521 P001.0587;01375 P001.0594;01623 P001.0590;01695 P001.0595;01776 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4551) 2097152, degreeTerms% "00808 1;00820 -1;03814 -1;04102 -1;04026 -1;04599 -1;04784 -1;05585 -1;05306 -1;06511 -1;04818 -1;05620 -1;05341 -1;06553 -1;07158 -1;07682 -1;07531 -1;08044 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00820 P001.0452;03814 P001.0501;04026 P001.0502;04102 P001.0503;04599 P001.0504;04784 P001.0486;05306 P001.0488;05585 P001.0490;06511 P001.0492;04818 P001.0505;05341 P001.0506;05620 P001.0507;06553 P001.0508;07158 P001.0494;07531 P001.0496;07682 P001.0498;08044 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-610433) 67108864, degreeTerms% "00808 1;00811 -1;03927 -1;04102 -1;04517 -1;04599 -1;05414 -1;05585 -1;06259 -1;06511 -1;05452 -1;05620 -1;06301 -1;06553 -1;07598 -1;07682 -1;07844 -1;08044 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00811 P001.0452;03927 P001.0513;04102 P001.0503;04517 P004.1530;04599 P001.0504;05414 P001.0489;05585 P001.0490;06259 P001.0491;06511 P001.0492;05452 P004.1303;05620 P001.0507;06301 P001.0512;06553 P001.0508;07598 P001.0497;07682 P001.0498;07844 P001.0499;08044 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2411375) 67108864, degreeTerms% "00808 1;00815 -1;03885 -1;04026 -1;04517 -1;04599 -1;05014 -1;05306 -1;06259 -1;06511 -1;05046 -1;05341 -1;06301 -1;06553 -1;07441 -1;07531 -1;07844 -1;08044 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00815 P001.0452;03885 P004.1595;04026 P001.0502;04517 P004.1530;04599 P001.0504;05014 P001.0487;05306 P001.0488;06259 P001.0491;06511 P001.0492;05046 P001.0511;05341 P001.0506;06301 P001.0512;06553 P001.0508;07441 P001.0495;07531 P001.0496;07844 P001.0499;08044 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1748997) 67108864, degreeTerms% "00808 1;00810 -1;04697 -1;04784 -1;05414 -1;05585 -1;05014 -1;05306 -1;06259 -1;06511 -1;07040 -1;07158 -1;07598 -1;07682 -1;07441 -1;07531 -1;07844 -1;08044 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00810 P001.0452;04697 P001.0485;04784 P001.0486;05014 P001.0487;05306 P001.0488;05414 P001.0489;05585 P001.0490;06259 P001.0491;06511 P001.0492;07040 P001.0493;07158 P001.0494;07441 P001.0495;07531 P001.0496;07598 P001.0497;07682 P001.0498;07844 P001.0499;08044 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (409121) 33554432, degreeTerms% "00808 1;00809 -1;04729 -1;04818 -1;05452 -1;05620 -1;05046 -1;05341 -1;06301 -1;06553 -1;07040 -1;07158 -1;07598 -1;07682 -1;07441 -1;07531 -1;07844 -1;08044 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00809 P001.0452;04729 P001.0515;04818 P001.0505;05046 P001.0511;05341 P001.0506;05452 P004.1303;05620 P001.0507;06301 P001.0512;06553 P001.0508;07040 P001.0493;07158 P001.0494;07441 P001.0495;07531 P001.0496;07598 P001.0497;07682 P001.0498;07844 P001.0499;08044 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-108735) 2097152, degreeTerms% "03922 1;03928 -1;15968 -1;16038 -1;16293 -1;16473 -1;16339 -1;16563 -1;17686 -1;17801 -1;16722 -1;16941 -1;18134 -1;18529 -1;18231 -1;18650 -1;19070 -1;19569 -1;16734 -1;16954 -1;18140 -1;18536 -1;18237 -1;18657 -1;19077 -1;19577 -1;19395 -1;19457 -1;20024 -1;20096 -1;20127 -1;20198 -1;20268 -1;20355 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03928 P001.0609;15968 P004.1532;16038 P004.1533;16293 P004.1534;16473 P004.1535;16339 P005.1601;16563 P004.1537;17686 P004.1538;17801 P004.1539;16722 P004.1540;16941 P004.1541;18134 P004.1542;18529 P004.1543;18231 P004.1544;18650 P004.1545;19070 P004.1546;19569 P004.1547;16734 P004.1548;16954 P004.1549;18140 P004.1550;18536 P004.1551;18237 P004.1552;18657 P004.1553;19077 P004.1554;19577 P004.1555;19395 P004.1556;19457 P004.1557;20024 P004.1558;20096 P004.1559;20127 P004.1560;20198 P004.1561;20268 P004.1562;20355 P004.1563"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-283353) 8388608, degreeTerms% "03922 1;03927 -1;16019 -1;16038 -1;16421 -1;16473 -1;16515 -1;16563 -1;17772 -1;17801 -1;16896 -1;16941 -1;18439 -1;18529 -1;18612 -1;18650 -1;19514 -1;19569 -1;16908 -1;16954 -1;18446 -1;18536 -1;18620 -1;18657 -1;19522 -1;19577 -1;18977 -1;19457 -1;20057 -1;20096 -1;20159 -1;20198 -1;20307 -1;20355 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03927 P001.0609;16019 P004.1564;16038 P004.1533;16421 P004.1565;16473 P004.1535;16515 P004.1566;16563 P004.1537;17772 P004.1567;17801 P004.1539;16896 P004.1568;16941 P004.1541;18439 P004.1569;18529 P004.1543;18612 P004.1596;18650 P004.1545;19514 P004.1571;19569 P004.1547;16908 P004.1572;16954 P004.1549;18446 P004.1573;18536 P004.1551;18620 P005.1602;18657 P004.1553;19522 P004.1575;19577 P004.1555;18977 P004.1576;19457 P004.1557;20057 P004.1577;20096 P004.1559;20159 P004.1578;20198 P004.1561;20307 P004.1579;20355 P004.1563"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1721529) 67108864, degreeTerms% "03922 1;03926 -1;16219 -1;16293 -1;16421 -1;16473 -1;17657 -1;17686 -1;17772 -1;17801 -1;18062 -1;18134 -1;18439 -1;18529 -1;19025 -1;19070 -1;19514 -1;19569 -1;18068 -1;18140 -1;18446 -1;18536 -1;19032 -1;19077 -1;19522 -1;19577 -1;20004 -1;20024 -1;20057 -1;20096 -1;20229 -1;20268 -1;20307 -1;20355 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03926 P001.0609;16219 P004.1580;16293 P004.1534;16421 P004.1565;16473 P004.1535;17657 P004.1581;17686 P004.1538;17772 P004.1567;17801 P004.1539;18062 P004.1582;18134 P004.1542;18439 P004.1569;18529 P004.1543;19025 P004.1583;19070 P004.1546;19514 P004.1571;19569 P004.1547;18068 P004.1584;18140 P004.1550;18446 P004.1573;18536 P004.1551;19032 P004.1585;19077 P004.1554;19522 P004.1575;19577 P004.1555;20004 P004.1586;20024 P004.1558;20057 P004.1577;20096 P004.1559;20229 P004.1587;20268 P004.1562;20307 P004.1579;20355 P004.1563"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-128475) 4194304, degreeTerms% "03922 1;03925 -1;16249 -1;16339 -1;16515 -1;16563 -1;17657 -1;17686 -1;17772 -1;17801 -1;18200 -1;18231 -1;18612 -1;18650 -1;19025 -1;19070 -1;19514 -1;19569 -1;18207 -1;18237 -1;18620 -1;18657 -1;19032 -1;19077 -1;19522 -1;19577 -1;20109 -1;20127 -1;20159 -1;20198 -1;20229 -1;20268 -1;20307 -1;20355 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03925 P001.0609;16249 P004.1588;16339 P005.1601;16515 P004.1566;16563 P004.1537;17657 P004.1581;17686 P004.1538;17772 P004.1567;17801 P004.1539;18200 P004.1597;18231 P004.1544;18612 P004.1596;18650 P004.1545;19025 P004.1583;19070 P004.1546;19514 P004.1571;19569 P004.1547;18207 P005.1603;18237 P004.1552;18620 P005.1602;18657 P004.1553;19032 P004.1585;19077 P004.1554;19522 P004.1575;19577 P004.1555;20109 P004.1591;20127 P004.1560;20159 P004.1578;20198 P004.1561;20229 P004.1587;20268 P004.1562;20307 P004.1579;20355 P004.1563"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-140035) 67108864, degreeTerms% "03922 1;03924 -1;16673 -1;16722 -1;16896 -1;16941 -1;18062 -1;18134 -1;18439 -1;18529 -1;18200 -1;18231 -1;18612 -1;18650 -1;19025 -1;19070 -1;19514 -1;19569 -1;18929 -1;19395 -1;18977 -1;19457 -1;20004 -1;20024 -1;20057 -1;20096 -1;20109 -1;20127 -1;20159 -1;20198 -1;20229 -1;20268 -1;20307 -1;20355 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03924 P001.0609;16673 P004.1593;16722 P004.1540;16896 P004.1568;16941 P004.1541;18062 P004.1582;18134 P004.1542;18439 P004.1569;18529 P004.1543;18200 P004.1597;18231 P004.1544;18612 P004.1596;18650 P004.1545;19025 P004.1583;19070 P004.1546;19514 P004.1571;19569 P004.1547;18929 P004.1594;19395 P004.1556;18977 P004.1576;19457 P004.1557;20004 P004.1586;20024 P004.1558;20057 P004.1577;20096 P004.1559;20109 P004.1591;20127 P004.1560;20159 P004.1578;20198 P004.1561;20229 P004.1587;20268 P004.1562;20307 P004.1579;20355 P004.1563"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (299293) 67108864, degreeTerms% "03922 1;03923 -1;16684 -1;16734 -1;16908 -1;16954 -1;18068 -1;18140 -1;18446 -1;18536 -1;18207 -1;18237 -1;18620 -1;18657 -1;19032 -1;19077 -1;19522 -1;19577 -1;18929 -1;19395 -1;18977 -1;19457 -1;20004 -1;20024 -1;20057 -1;20096 -1;20109 -1;20127 -1;20159 -1;20198 -1;20229 -1;20268 -1;20307 -1;20355 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03923 P001.0609;16684 P004.1598;16734 P004.1548;16908 P004.1572;16954 P004.1549;18068 P004.1584;18140 P004.1550;18446 P004.1573;18536 P004.1551;18207 P005.1603;18237 P004.1552;18620 P005.1602;18657 P004.1553;19032 P004.1585;19077 P004.1554;19522 P004.1575;19577 P004.1555;18929 P004.1594;19395 P004.1556;18977 P004.1576;19457 P004.1557;20004 P004.1586;20024 P004.1558;20057 P004.1577;20096 P004.1559;20109 P004.1591;20127 P004.1560;20159 P004.1578;20198 P004.1561;20229 P004.1587;20268 P004.1562;20307 P004.1579;20355 P004.1563"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-11997061) 67108864, degreeTerms% "00056 1;00062 -1;00150 -1;00348 -2;00623 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00062 P001.0442;00150 P001.0448;00348 P001.0445;00348 P001.0449;00623 P001.0447"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3213741) 67108864, degreeTerms% "00056 1;00057 -1;00200 -1;00348 -1;00502 -1;00623 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00057 P001.0599;00200 P001.0444;00348 P001.0445;00502 P001.0446;00623 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3213741) 67108864, degreeTerms% "00056 1;00057 -1;00200 -1;00348 -1;00502 -1;00623 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00138 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (42003) 33554432, degreeTerms% "00138 1;00151 -1;00738 -1;00961 -1;00905 -2;01560 -2;01542 -1;01792 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00151 P001.0448;00738 P001.0584;00905 P001.0585;00905 P001.0586;01542 P001.0587;00961 P001.0588;01560 P001.0589;01560 P001.0590;01792 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00138 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-890211) 8388608, degreeTerms% "00138 1;00139 -1;00830 -1;00961 -1;01312 -2;01560 -2;01711 -1;01792 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00139 P001.0448;00830 P001.0592;00961 P001.0588;01312 P001.0593;01560 P001.0589;01312 P001.0594;01560 P001.0590;01711 P001.0595;01792 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00138 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-341625) 16777216, degreeTerms% "00138 1;00142 -1;00766 -1;00905 -1;01312 -1;01560 -1;01294 -1;01542 -1;01711 -1;01792 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00142 P001.0600;00766 P001.0596;00905 P001.0585;01294 P001.0597;01542 P001.0587;01312 P001.0593;01560 P001.0589;01711 P001.0595;01792 P001.0591"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-341625) 16777216, degreeTerms% "00138 1;00142 -1;00766 -1;00905 -1;01312 -1;01560 -1;01294 -1;01542 -1;01711 -1;01792 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-37655) 2097152, degreeTerms% "00827 1;00836 -1;03820 -1;04107 -1;04032 -1;04604 -1;04797 -2;05592 -2;05313 -2;06518 -2;07164 -1;07688 -1;07537 -1;08050 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00836 P001.0452;03820 P001.0501;04032 P001.0502;04107 P001.0503;04604 P001.0504;04797 P001.0486;05313 P001.0488;05592 P001.0490;06518 P001.0492;04797 P001.0505;05313 P001.0506;05592 P001.0507;06518 P001.0508;07164 P001.0494;07537 P001.0496;07688 P001.0498;08050 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-366307) 16777216, degreeTerms% "00827 1;00829 -1;03933 -1;04107 -1;04522 -1;04604 -1;05426 -2;05592 -2;06266 -2;06518 -2;07604 -1;07688 -1;07850 -1;08050 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00829 P001.0452;03933 P001.0513;04107 P001.0503;04522 P004.1530;04604 P001.0504;05426 P001.0489;05592 P001.0490;06266 P001.0491;06518 P001.0492;05426 P001.0514;05592 P001.0507;06266 P001.0512;06518 P001.0508;07604 P001.0497;07688 P001.0498;07850 P001.0499;08050 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (58653) 4194304, degreeTerms% "00827 1;00832 -1;03890 -1;04032 -1;04522 -1;04604 -1;05021 -2;05313 -2;06266 -2;06518 -2;07447 -1;07537 -1;07850 -1;08050 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00832 P001.0452;03890 P004.1595;04032 P001.0502;04522 P004.1530;04604 P001.0504;05021 P001.0487;05313 P001.0488;06266 P001.0491;06518 P001.0492;05021 P001.0511;05313 P001.0506;06266 P001.0512;06518 P001.0508;07447 P001.0495;07537 P001.0496;07850 P001.0499;08050 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (142425) 8388608, degreeTerms% "00827 1;00828 -1;04709 -1;04797 -1;05426 -1;05592 -1;05021 -1;05313 -1;06266 -1;06518 -1;07046 -1;07164 -1;07604 -1;07688 -1;07447 -1;07537 -1;07850 -1;08050 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00828 P001.0484;04709 P001.0485;04797 P001.0486;05021 P001.0487;05313 P001.0488;05426 P001.0489;05592 P001.0490;06266 P001.0491;06518 P001.0492;07046 P001.0493;07164 P001.0494;07447 P001.0495;07537 P001.0496;07604 P001.0497;07688 P001.0498;07850 P001.0499;08050 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (142425) 8388608, degreeTerms% "00827 1;00828 -1;04709 -1;04797 -1;05426 -1;05592 -1;05021 -1;05313 -1;06266 -1;06518 -1;07046 -1;07164 -1;07604 -1;07688 -1;07447 -1;07537 -1;07850 -1;08050 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3411779) 16777216, degreeTerms% "03929 1;03934 -1;15969 -1;16039 -1;16294 -1;16474 -1;16340 -1;16564 -1;17687 -1;17802 -1;16725 -2;16943 -2;18135 -2;18530 -2;18232 -2;18651 -2;19071 -2;19570 -2;19396 -1;19458 -1;20025 -1;20097 -1;20128 -1;20199 -1;20269 -1;20356 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03934 P001.0609;15969 P004.1532;16039 P004.1533;16294 P004.1534;16474 P004.1535;16340 P005.1601;16564 P004.1537;17687 P004.1538;17802 P004.1539;16725 P004.1540;16943 P004.1541;18135 P004.1542;18530 P004.1543;18232 P004.1544;18651 P004.1545;19071 P004.1546;19570 P004.1547;16725 P004.1548;16943 P004.1549;18135 P004.1550;18530 P004.1551;18232 P004.1552;18651 P004.1553;19071 P004.1554;19570 P004.1555;19396 P004.1556;19458 P004.1557;20025 P004.1558;20097 P004.1559;20128 P004.1560;20199 P004.1561;20269 P004.1562;20356 P004.1563"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1556569) 8388608, degreeTerms% "03929 1;03933 -1;16020 -1;16039 -1;16422 -1;16474 -1;16516 -1;16564 -1;17773 -1;17802 -1;16898 -2;16943 -2;18440 -2;18530 -2;18614 -2;18651 -2;19515 -2;19570 -2;18978 -1;19458 -1;20058 -1;20097 -1;20160 -1;20199 -1;20308 -1;20356 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03933 P001.0609;16020 P004.1564;16039 P004.1533;16422 P004.1565;16474 P004.1535;16516 P004.1566;16564 P004.1537;17773 P004.1567;17802 P004.1539;16898 P004.1568;16943 P004.1541;18440 P004.1569;18530 P004.1543;18614 P004.1596;18651 P004.1545;19515 P004.1571;19570 P004.1547;16898 P004.1572;16943 P004.1549;18440 P004.1573;18530 P004.1551;18614 P005.1602;18651 P004.1553;19515 P004.1575;19570 P004.1555;18978 P004.1576;19458 P004.1557;20058 P004.1577;20097 P004.1559;20160 P004.1578;20199 P004.1561;20308 P004.1579;20356 P004.1563"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (643679) 16777216, degreeTerms% "03929 1;03932 -1;16220 -1;16294 -1;16422 -1;16474 -1;17658 -1;17687 -1;17773 -1;17802 -1;18063 -2;18135 -2;18440 -2;18530 -2;19026 -2;19071 -2;19515 -2;19570 -2;20005 -1;20025 -1;20058 -1;20097 -1;20230 -1;20269 -1;20308 -1;20356 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03932 P001.0609;16220 P004.1580;16294 P004.1534;16422 P004.1565;16474 P004.1535;17658 P004.1581;17687 P004.1538;17773 P004.1567;17802 P004.1539;18063 P004.1582;18135 P004.1542;18440 P004.1569;18530 P004.1543;19026 P004.1583;19071 P004.1546;19515 P004.1571;19570 P004.1547;18063 P004.1584;18135 P004.1550;18440 P004.1573;18530 P004.1551;19026 P004.1585;19071 P004.1554;19515 P004.1575;19570 P004.1555;20005 P004.1586;20025 P004.1558;20058 P004.1577;20097 P004.1559;20230 P004.1587;20269 P004.1562;20308 P004.1579;20356 P004.1563"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-779497) 4194304, degreeTerms% "03929 1;03931 -1;16250 -1;16340 -1;16516 -1;16564 -1;17658 -1;17687 -1;17773 -1;17802 -1;18202 -2;18232 -2;18614 -2;18651 -2;19026 -2;19071 -2;19515 -2;19570 -2;20110 -1;20128 -1;20160 -1;20199 -1;20230 -1;20269 -1;20308 -1;20356 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03931 P001.0609;16250 P004.1588;16340 P005.1601;16516 P004.1566;16564 P004.1537;17658 P004.1581;17687 P004.1538;17773 P004.1567;17802 P004.1539;18202 P004.1597;18232 P004.1544;18614 P004.1596;18651 P004.1545;19026 P004.1583;19071 P004.1546;19515 P004.1571;19570 P004.1547;18202 P005.1603;18232 P004.1552;18614 P005.1602;18651 P004.1553;19026 P004.1585;19071 P004.1554;19515 P004.1575;19570 P004.1555;20110 P004.1591;20128 P004.1560;20160 P004.1578;20199 P004.1561;20230 P004.1587;20269 P004.1562;20308 P004.1579;20356 P004.1563"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1348957) 67108864, degreeTerms% "03929 1;03930 -1;16675 -1;16725 -1;16898 -1;16943 -1;18063 -1;18135 -1;18440 -1;18530 -1;18202 -1;18232 -1;18614 -1;18651 -1;19026 -1;19071 -1;19515 -1;19570 -1;18930 -1;19396 -1;18978 -1;19458 -1;20005 -1;20025 -1;20058 -1;20097 -1;20110 -1;20128 -1;20160 -1;20199 -1;20230 -1;20269 -1;20308 -1;20356 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03930 P004.1592;16675 P004.1593;16725 P004.1540;16898 P004.1568;16943 P004.1541;18063 P004.1582;18135 P004.1542;18440 P004.1569;18530 P004.1543;18202 P004.1597;18232 P004.1544;18614 P004.1596;18651 P004.1545;19026 P004.1583;19071 P004.1546;19515 P004.1571;19570 P004.1547;18930 P004.1594;19396 P004.1556;18978 P004.1576;19458 P004.1557;20005 P004.1586;20025 P004.1558;20058 P004.1577;20097 P004.1559;20110 P004.1591;20128 P004.1560;20160 P004.1578;20199 P004.1561;20230 P004.1587;20269 P004.1562;20308 P004.1579;20356 P004.1563"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1348957) 67108864, degreeTerms% "03929 1;03930 -1;16675 -1;16725 -1;16898 -1;16943 -1;18063 -1;18135 -1;18440 -1;18530 -1;18202 -1;18232 -1;18614 -1;18651 -1;19026 -1;19071 -1;19515 -1;19570 -1;18930 -1;19396 -1;18978 -1;19458 -1;20005 -1;20025 -1;20058 -1;20097 -1;20110 -1;20128 -1;20160 -1;20199 -1;20230 -1;20269 -1;20308 -1;20356 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1846283) 67108864, degreeTerms% "00257 1;00263 -1;00857 -1;01407 -1;01267 -1;02198 -1;01928 -1;02769 -1;02192 -1;03081 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00263 P001.0464;00857 P001.0465;01267 P001.0453;01928 P001.0461;02192 P001.0455;01407 P001.0466;02198 P001.0457;02769 P001.0463;03081 P001.0459"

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

end EN.Certificate.ReplayDegreeRows.Rows02032
end
