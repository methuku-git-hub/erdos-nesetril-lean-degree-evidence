module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayCompactTargets

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (19167) 67108864, degreeTerms% "03834 1;03835 -1;16191 -1;16203 -1;16347 -1;16376 -1;16360 -1;16384 -1;16616 -1;16648 -1;16815 -2;16840 -2;17166 -2;17205 -2;17173 -2;17212 -2;17391 -2;17425 -2;17483 -1;17502 -1;17568 -1;17599 -1;17574 -1;17605 -1;17623 -1;17640 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03835 P004.1438;16191 P004.1439;16203 P004.1386;16347 P004.1416;16376 P004.1387;16360 P004.1431;16384 P004.1388;16616 P004.1417;16648 P004.1389;16815 P004.1440;16840 P004.1394;17166 P004.1420;17205 P004.1395;17173 P004.1433;17212 P004.1396;17391 P004.1421;17425 P004.1397;16815 P004.1441;16840 P004.1402;17166 P004.1424;17205 P004.1403;17173 P004.1435;17212 P004.1404;17391 P004.1425;17425 P004.1405;17483 P004.1442;17502 P004.1410;17568 P004.1428;17599 P004.1411;17574 P004.1437;17605 P004.1412;17623 P004.1429;17640 P004.1413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (19167) 67108864, degreeTerms% "03834 1;03835 -1;16191 -1;16203 -1;16347 -1;16376 -1;16360 -1;16384 -1;16616 -1;16648 -1;16815 -2;16840 -2;17166 -2;17205 -2;17173 -2;17212 -2;17391 -2;17425 -2;17483 -1;17502 -1;17568 -1;17599 -1;17574 -1;17605 -1;17623 -1;17640 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03835 P004.1438;16191 P004.1439;16203 P004.1386;16347 P004.1416;16376 P004.1387;16360 P004.1431;16384 P004.1388;16616 P004.1417;16648 P004.1389;16815 P004.1440;16840 P004.1394;17166 P004.1420;17205 P004.1395;17173 P004.1433;17212 P004.1396;17391 P004.1421;17425 P004.1397;16815 P004.1441;16840 P004.1402;17166 P004.1424;17205 P004.1403;17173 P004.1435;17212 P004.1404;17391 P004.1425;17425 P004.1405;17483 P004.1442;17502 P004.1410;17568 P004.1428;17599 P004.1411;17574 P004.1437;17605 P004.1412;17623 P004.1429;17640 P004.1413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00110 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-220923) 33554432, degreeTerms% "00110 1;00112 -1;00327 -1;00574 -2;00716 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00112 P001.0443;00327 P001.0481;00574 P001.0478;00574 P001.0482;00716 P001.0480"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00110 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (24773) 8388608, degreeTerms% "00110 1;00111 -1;00382 -1;00574 -1;00643 -1;00716 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00111 P001.0569;00382 P001.0477;00574 P001.0478;00643 P001.0479;00716 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00110 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (24773) 8388608, degreeTerms% "00110 1;00111 -1;00382 -1;00574 -1;00643 -1;00716 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00111 P001.0569;00382 P001.0477;00574 P001.0478;00643 P001.0479;00716 P001.0480"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1910473) 33554432, degreeTerms% "00324 1;00327 -1;00903 -1;01482 -2;02307 -1;02460 -1;02860 -2;03371 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00327 P001.0481;00903 P001.0523;01482 P001.0524;01482 P001.0525;02307 P001.0526;02460 P001.0527;02860 P001.0528;02860 P001.0570;03371 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1568891) 67108864, degreeTerms% "00324 1;00326 -1;01140 -1;01482 -1;02064 -1;02307 -1;02606 -1;02860 -1;03125 -1;03371 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00326 P001.0571;01140 P001.0572;01482 P001.0524;02064 P001.0532;02307 P001.0526;02606 P001.0573;02860 P001.0528;03125 P001.0534;03371 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1568891) 67108864, degreeTerms% "00324 1;00326 -1;01140 -1;01482 -1;02064 -1;02307 -1;02606 -1;02860 -1;03125 -1;03371 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00326 P001.0571;01140 P001.0572;01482 P001.0524;02064 P001.0532;02307 P001.0526;02606 P001.0573;02860 P001.0528;03125 P001.0534;03371 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2434807) 33554432, degreeTerms% "00324 1;00325 -1;01985 -1;02460 -1;02606 -2;02860 -2;03125 -1;03371 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00325 P001.0481;01985 P001.0537;02460 P001.0527;02606 P001.0573;02860 P001.0528;02606 P001.0536;02860 P001.0570;03125 P001.0534;03371 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (274209) 67108864, degreeTerms% "00900 1;00903 -1;03842 -1;04137 -2;04651 -1;04867 -2;05711 -4;06867 -2;07335 -1;07922 -2;08167 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00903 P001.0523;03842 P001.0538;04137 P001.0539;04137 P001.0540;04651 P001.0541;04867 P001.0542;05711 P001.0543;05711 P001.0574;06867 P001.0545;04867 P001.0546;05711 P001.0547;05711 P001.0575;06867 P001.0549;07335 P001.0550;07922 P001.0551;07922 P001.0552;08167 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-883063) 67108864, degreeTerms% "00900 1;00902 -1;03978 -1;04137 -1;04570 -1;04651 -1;05510 -2;05711 -2;06667 -2;06867 -2;07722 -1;07922 -1;08077 -1;08167 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00902 P001.0576;03978 P001.0554;04137 P001.0539;04570 P001.0555;04651 P001.0541;05510 P001.0556;05711 P001.0543;06667 P001.0557;06867 P001.0545;05510 P001.0558;05711 P001.0547;06667 P001.0559;06867 P001.0549;07722 P001.0560;07922 P001.0551;08077 P001.0561;08167 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-883063) 67108864, degreeTerms% "00900 1;00902 -1;03978 -1;04137 -1;04570 -1;04651 -1;05510 -2;05711 -2;06667 -2;06867 -2;07722 -1;07922 -1;08077 -1;08167 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00902 P001.0576;03978 P001.0554;04137 P001.0539;04570 P001.0555;04651 P001.0541;05510 P001.0556;05711 P001.0543;06667 P001.0557;06867 P001.0545;05510 P001.0558;05711 P001.0547;06667 P001.0559;06867 P001.0549;07722 P001.0560;07922 P001.0551;08077 P001.0561;08167 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-253787) 33554432, degreeTerms% "00900 1;00901 -1;04794 -1;04867 -1;05510 -2;05711 -2;06667 -1;06867 -1;07225 -1;07335 -1;07722 -2;07922 -2;08077 -1;08167 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00901 P001.0566;04794 P001.0567;04867 P001.0542;05510 P001.0556;05711 P001.0543;05510 P001.0563;05711 P001.0574;06667 P001.0557;06867 P001.0545;07225 P001.0568;07335 P001.0550;07722 P001.0560;07922 P001.0551;07722 P001.0565;07922 P001.0552;08077 P001.0561;08167 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-253787) 33554432, degreeTerms% "00900 1;00901 -1;04794 -1;04867 -1;05510 -2;05711 -2;06667 -1;06867 -1;07225 -1;07335 -1;07722 -2;07922 -2;08077 -1;08167 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00901 P001.0566;04794 P001.0567;04867 P001.0542;05510 P001.0556;05711 P001.0543;05510 P001.0563;05711 P001.0574;06667 P001.0557;06867 P001.0545;07225 P001.0568;07335 P001.0550;07722 P001.0560;07922 P001.0551;07722 P001.0565;07922 P001.0552;08077 P001.0561;08167 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-376499) 67108864, degreeTerms% "03839 1;03842 -1;15949 -1;16002 -2;16167 -1;16205 -3;16379 -6;16649 -3;16841 -3;17206 -6;17426 -3;17503 -1;17600 -2;17641 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03842 P001.0538;15949 P004.1382;16002 P004.1383;16002 P004.1384;16167 P004.1385;16205 P004.1386;16379 P004.1387;16379 P004.1443;16649 P004.1389;16205 P004.1390;16379 P004.1391;16379 P004.1444;16649 P004.1393;16841 P004.1394;17206 P004.1395;17206 P004.1396;17426 P004.1397;16205 P004.1398;16379 P004.1399;16379 P004.1445;16649 P004.1401;16841 P004.1402;17206 P004.1403;17206 P004.1404;17426 P004.1405;16841 P004.1406;17206 P004.1407;17206 P004.1408;17426 P004.1409;17503 P004.1410;17600 P004.1411;17600 P004.1412;17641 P004.1413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (630527) 67108864, degreeTerms% "03839 1;03841 -1;15976 -1;16002 -1;16153 -1;16167 -1;16349 -3;16379 -3;16617 -3;16649 -3;17167 -3;17206 -3;17392 -3;17426 -3;17569 -1;17600 -1;17624 -1;17641 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03841 P004.1446;15976 P004.1414;16002 P004.1383;16153 P004.1415;16167 P004.1385;16349 P004.1416;16379 P004.1387;16617 P004.1417;16649 P004.1389;16349 P004.1418;16379 P004.1391;16617 P004.1419;16649 P004.1393;17167 P004.1420;17206 P004.1395;17392 P004.1421;17426 P004.1397;16349 P004.1422;16379 P004.1399;16617 P004.1423;16649 P004.1401;17167 P004.1424;17206 P004.1403;17392 P004.1425;17426 P004.1405;17167 P004.1426;17206 P004.1407;17392 P004.1427;17426 P004.1409;17569 P004.1428;17600 P004.1411;17624 P004.1429;17641 P004.1413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (630527) 67108864, degreeTerms% "03839 1;03841 -1;15976 -1;16002 -1;16153 -1;16167 -1;16349 -3;16379 -3;16617 -3;16649 -3;17167 -3;17206 -3;17392 -3;17426 -3;17569 -1;17600 -1;17624 -1;17641 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03841 P004.1446;15976 P004.1414;16002 P004.1383;16153 P004.1415;16167 P004.1385;16349 P004.1416;16379 P004.1387;16617 P004.1417;16649 P004.1389;16349 P004.1418;16379 P004.1391;16617 P004.1419;16649 P004.1393;17167 P004.1420;17206 P004.1395;17392 P004.1421;17426 P004.1397;16349 P004.1422;16379 P004.1399;16617 P004.1423;16649 P004.1401;17167 P004.1424;17206 P004.1403;17392 P004.1425;17426 P004.1405;17167 P004.1426;17206 P004.1407;17392 P004.1427;17426 P004.1409;17569 P004.1428;17600 P004.1411;17624 P004.1429;17641 P004.1413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-109705) 16777216, degreeTerms% "03839 1;03840 -1;16192 -1;16205 -1;16349 -2;16379 -2;16617 -1;16649 -1;16816 -2;16841 -2;17167 -4;17206 -4;17392 -2;17426 -2;17484 -1;17503 -1;17569 -2;17600 -2;17624 -1;17641 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03840 P004.1438;16192 P004.1439;16205 P004.1386;16349 P004.1416;16379 P004.1387;16349 P004.1431;16379 P004.1443;16617 P004.1417;16649 P004.1389;16816 P004.1440;16841 P004.1394;17167 P004.1420;17206 P004.1395;17167 P004.1433;17206 P004.1396;17392 P004.1421;17426 P004.1397;16816 P004.1441;16841 P004.1402;17167 P004.1424;17206 P004.1403;17167 P004.1435;17206 P004.1404;17392 P004.1425;17426 P004.1405;17484 P004.1442;17503 P004.1410;17569 P004.1428;17600 P004.1411;17569 P004.1437;17600 P004.1412;17624 P004.1429;17641 P004.1413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-109705) 16777216, degreeTerms% "03839 1;03840 -1;16192 -1;16205 -1;16349 -2;16379 -2;16617 -1;16649 -1;16816 -2;16841 -2;17167 -4;17206 -4;17392 -2;17426 -2;17484 -1;17503 -1;17569 -2;17600 -2;17624 -1;17641 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03840 P004.1438;16192 P004.1439;16205 P004.1386;16349 P004.1416;16379 P004.1387;16349 P004.1431;16379 P004.1443;16617 P004.1417;16649 P004.1389;16816 P004.1440;16841 P004.1394;17167 P004.1420;17206 P004.1395;17167 P004.1433;17206 P004.1396;17392 P004.1421;17426 P004.1397;16816 P004.1441;16841 P004.1402;17167 P004.1424;17206 P004.1403;17167 P004.1435;17206 P004.1404;17392 P004.1425;17426 P004.1405;17484 P004.1442;17503 P004.1410;17569 P004.1428;17600 P004.1411;17569 P004.1437;17600 P004.1412;17624 P004.1429;17641 P004.1413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-109705) 16777216, degreeTerms% "03839 1;03840 -1;16192 -1;16205 -1;16349 -2;16379 -2;16617 -1;16649 -1;16816 -2;16841 -2;17167 -4;17206 -4;17392 -2;17426 -2;17484 -1;17503 -1;17569 -2;17600 -2;17624 -1;17641 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03840 P004.1438;16192 P004.1439;16205 P004.1386;16349 P004.1416;16379 P004.1387;16349 P004.1431;16379 P004.1443;16617 P004.1417;16649 P004.1389;16816 P004.1440;16841 P004.1394;17167 P004.1420;17206 P004.1395;17167 P004.1433;17206 P004.1396;17392 P004.1421;17426 P004.1397;16816 P004.1441;16841 P004.1402;17167 P004.1424;17206 P004.1403;17167 P004.1435;17206 P004.1404;17392 P004.1425;17426 P004.1405;17484 P004.1442;17503 P004.1410;17569 P004.1428;17600 P004.1411;17569 P004.1437;17600 P004.1412;17624 P004.1429;17641 P004.1413"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6903633) 67108864, degreeTerms% "00358 1;00362 -1;00924 -1;01498 -1;01577 -1;02323 -1;02448 -1;02839 -1;02957 -1;03392 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00362 P001.0481;00924 P001.0523;01498 P001.0524;01577 P001.0525;02323 P001.0526;02448 P001.0577;02839 P001.0528;02957 P001.0570;03392 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2438867) 33554432, degreeTerms% "00358 1;00361 -1;01161 -1;01498 -1;02085 -1;02323 -1;02585 -1;02839 -1;03146 -1;03392 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00361 P001.0481;01161 P001.0572;01498 P001.0524;02085 P001.0532;02323 P001.0526;02585 P001.0573;02839 P001.0528;03146 P001.0534;03392 P001.0530"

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6113045) 67108864, degreeTerms% "00358 1;00360 -1;01203 -1;01577 -1;02085 -1;02323 -1;02661 -1;02957 -1;03146 -1;03392 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00360 P001.0481;01203 P001.0535;01577 P001.0525;02085 P001.0532;02323 P001.0526;02661 P001.0536;02957 P001.0570;03146 P001.0534;03392 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1097647) 16777216, degreeTerms% "00358 1;00359 -1;01878 -1;02448 -1;02585 -1;02839 -1;02661 -1;02957 -1;03146 -1;03392 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00359 P001.0481;01878 P001.0537;02448 P001.0577;02585 P001.0573;02839 P001.0528;02661 P001.0536;02957 P001.0570;03146 P001.0534;03392 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-231373) 33554432, degreeTerms% "00919 1;00924 -1;03848 -1;04143 -1;04167 -1;04657 -1;04862 -1;05704 -1;05751 -1;06874 -1;04873 -1;05718 -1;05758 -1;06881 -1;07342 -1;07929 -1;07961 -1;08174 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00924 P001.0523;03848 P001.0538;04143 P001.0539;04167 P001.0540;04657 P001.0541;04862 P001.0578;05704 P001.0543;05751 P001.0574;06874 P001.0545;04873 P001.0546;05718 P001.0547;05758 P001.0548;06881 P001.0549;07342 P001.0550;07929 P001.0551;07961 P001.0552;08174 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (702947) 67108864, degreeTerms% "00919 1;00923 -1;03985 -1;04143 -1;04577 -1;04657 -1;05503 -1;05704 -1;06674 -1;06874 -1;05517 -1;05718 -1;06681 -1;06881 -1;07729 -1;07929 -1;08084 -1;08174 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00923 P001.0523;03985 P001.0554;04143 P001.0539;04577 P001.0555;04657 P001.0541;05503 P001.0556;05704 P001.0543;06674 P001.0557;06874 P001.0545;05517 P001.0558;05718 P001.0547;06681 P001.0559;06881 P001.0549;07729 P001.0560;07929 P001.0551;08084 P001.0561;08174 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1073611) 67108864, degreeTerms% "00919 1;00922 -1;04010 -1;04167 -1;04577 -1;04657 -1;05552 -1;05751 -1;06674 -1;06874 -1;05594 -1;05758 -1;06681 -1;06881 -1;07761 -1;07961 -1;08084 -1;08174 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00922 P001.0523;04010 P001.0562;04167 P001.0540;04577 P001.0555;04657 P001.0541;05552 P001.0563;05751 P001.0574;06674 P001.0557;06874 P001.0545;05594 P001.0564;05758 P001.0548;06681 P001.0559;06881 P001.0549;07761 P001.0565;07961 P001.0552;08084 P001.0561;08174 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-893871) 33554432, degreeTerms% "00919 1;00921 -1;04763 -1;04862 -1;05503 -1;05704 -1;05552 -1;05751 -1;06674 -1;06874 -1;07232 -1;07342 -1;07729 -1;07929 -1;07761 -1;07961 -1;08084 -1;08174 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00921 P001.0523;04763 P001.0567;04862 P001.0578;05503 P001.0556;05704 P001.0543;05552 P001.0563;05751 P001.0574;06674 P001.0557;06874 P001.0545;07232 P001.0568;07342 P001.0550;07729 P001.0560;07929 P001.0551;07761 P001.0565;07961 P001.0552;08084 P001.0561;08174 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-375693) 67108864, degreeTerms% "00919 1;00920 -1;04801 -1;04873 -1;05517 -1;05718 -1;05594 -1;05758 -1;06681 -1;06881 -1;07232 -1;07342 -1;07729 -1;07929 -1;07761 -1;07961 -1;08084 -1;08174 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00920 P001.0523;04801 P001.0579;04873 P001.0546;05517 P001.0558;05718 P001.0547;05594 P001.0564;05758 P001.0548;06681 P001.0559;06881 P001.0549;07232 P001.0568;07342 P001.0550;07729 P001.0560;07929 P001.0551;07761 P001.0565;07961 P001.0552;08084 P001.0561;08174 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (729625) 67108864, degreeTerms% "03843 1;03848 -1;15950 -1;16003 -1;16007 -1;16168 -1;16204 -1;16378 -1;16385 -1;16650 -1;16206 -2;16380 -2;16386 -2;16651 -2;16842 -2;17207 -2;17213 -2;17427 -2;16843 -1;17208 -1;17214 -1;17428 -1;17504 -1;17601 -1;17606 -1;17642 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03848 P001.0538;15950 P004.1382;16003 P004.1383;16007 P004.1384;16168 P004.1385;16204 P004.1447;16378 P004.1387;16385 P004.1443;16650 P004.1389;16206 P004.1390;16380 P004.1391;16386 P004.1392;16651 P004.1393;16842 P004.1394;17207 P004.1395;17213 P004.1396;17427 P004.1397;16206 P004.1398;16380 P004.1399;16386 P004.1400;16651 P004.1401;16842 P004.1402;17207 P004.1403;17213 P004.1404;17427 P004.1405;16843 P004.1406;17208 P004.1407;17214 P004.1408;17428 P004.1409;17504 P004.1410;17601 P004.1411;17606 P004.1412;17642 P004.1413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (689711) 33554432, degreeTerms% "03843 1;03847 -1;15977 -1;16003 -1;16154 -1;16168 -1;16348 -1;16378 -1;16618 -1;16650 -1;16350 -2;16380 -2;16619 -2;16651 -2;17168 -2;17207 -2;17393 -2;17427 -2;17169 -1;17208 -1;17394 -1;17428 -1;17570 -1;17601 -1;17625 -1;17642 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03847 P001.0538;15977 P004.1414;16003 P004.1383;16154 P004.1415;16168 P004.1385;16348 P004.1416;16378 P004.1387;16618 P004.1417;16650 P004.1389;16350 P004.1418;16380 P004.1391;16619 P004.1419;16651 P004.1393;17168 P004.1420;17207 P004.1395;17393 P004.1421;17427 P004.1397;16350 P004.1422;16380 P004.1399;16619 P004.1423;16651 P004.1401;17168 P004.1424;17207 P004.1403;17393 P004.1425;17427 P004.1405;17169 P004.1426;17208 P004.1407;17394 P004.1427;17428 P004.1409;17570 P004.1428;17601 P004.1411;17625 P004.1429;17642 P004.1413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-515199) 16777216, degreeTerms% "03843 1;03846 -1;15981 -1;16007 -1;16154 -1;16168 -1;16355 -1;16385 -1;16618 -1;16650 -1;16361 -2;16386 -2;16619 -2;16651 -2;17174 -2;17213 -2;17393 -2;17427 -2;17175 -1;17214 -1;17394 -1;17428 -1;17575 -1;17606 -1;17625 -1;17642 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03846 P001.0538;15981 P004.1430;16007 P004.1384;16154 P004.1415;16168 P004.1385;16355 P004.1431;16385 P004.1443;16618 P004.1417;16650 P004.1389;16361 P004.1432;16386 P004.1392;16619 P004.1419;16651 P004.1393;17174 P004.1433;17213 P004.1396;17393 P004.1421;17427 P004.1397;16361 P004.1434;16386 P004.1400;16619 P004.1423;16651 P004.1401;17174 P004.1435;17213 P004.1404;17393 P004.1425;17427 P004.1405;17175 P004.1436;17214 P004.1408;17394 P004.1427;17428 P004.1409;17575 P004.1437;17606 P004.1412;17625 P004.1429;17642 P004.1413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_63_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (642587) 33554432, degreeTerms% "03843 1;03845 -1;16187 -1;16204 -1;16348 -1;16378 -1;16355 -1;16385 -1;16618 -1;16650 -1;16817 -2;16842 -2;17168 -2;17207 -2;17174 -2;17213 -2;17393 -2;17427 -2;17485 -1;17504 -1;17570 -1;17601 -1;17575 -1;17606 -1;17625 -1;17642 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03845 P001.0538;16187 P004.1439;16204 P004.1447;16348 P004.1416;16378 P004.1387;16355 P004.1431;16385 P004.1443;16618 P004.1417;16650 P004.1389;16817 P004.1440;16842 P004.1394;17168 P004.1420;17207 P004.1395;17174 P004.1433;17213 P004.1396;17393 P004.1421;17427 P004.1397;16817 P004.1441;16842 P004.1402;17168 P004.1424;17207 P004.1403;17174 P004.1435;17213 P004.1404;17393 P004.1425;17427 P004.1405;17485 P004.1442;17504 P004.1410;17570 P004.1428;17601 P004.1411;17575 P004.1437;17606 P004.1412;17625 P004.1429;17642 P004.1413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5783) 16777216, degreeTerms% "03843 1;03844 -1;16193 -1;16206 -1;16350 -1;16380 -1;16361 -1;16386 -1;16619 -1;16651 -1;16817 -1;16842 -1;17168 -1;17207 -1;17174 -1;17213 -1;17393 -1;17427 -1;16818 -1;16843 -1;17169 -1;17208 -1;17175 -1;17214 -1;17394 -1;17428 -1;17485 -1;17504 -1;17570 -1;17601 -1;17575 -1;17606 -1;17625 -1;17642 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03844 P004.1448;16193 P004.1449;16206 P004.1390;16350 P004.1418;16380 P004.1391;16361 P004.1432;16386 P004.1392;16619 P004.1419;16651 P004.1393;16817 P004.1440;16842 P004.1394;17168 P004.1420;17207 P004.1395;17174 P004.1433;17213 P004.1396;17393 P004.1421;17427 P004.1397;16818 P004.1450;16843 P004.1406;17169 P004.1426;17208 P004.1407;17175 P004.1436;17214 P004.1408;17394 P004.1427;17428 P004.1409;17485 P004.1442;17504 P004.1410;17570 P004.1428;17601 P004.1411;17575 P004.1437;17606 P004.1412;17625 P004.1429;17642 P004.1413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (5783) 16777216, degreeTerms% "03843 1;03844 -1;16193 -1;16206 -1;16350 -1;16380 -1;16361 -1;16386 -1;16619 -1;16651 -1;16817 -1;16842 -1;17168 -1;17207 -1;17174 -1;17213 -1;17393 -1;17427 -1;16818 -1;16843 -1;17169 -1;17208 -1;17175 -1;17214 -1;17394 -1;17428 -1;17485 -1;17504 -1;17570 -1;17601 -1;17575 -1;17606 -1;17625 -1;17642 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03844 P004.1448;16193 P004.1449;16206 P004.1390;16350 P004.1418;16380 P004.1391;16361 P004.1432;16386 P004.1392;16619 P004.1419;16651 P004.1393;16817 P004.1440;16842 P004.1394;17168 P004.1420;17207 P004.1395;17174 P004.1433;17213 P004.1396;17393 P004.1421;17427 P004.1397;16818 P004.1450;16843 P004.1406;17169 P004.1426;17208 P004.1407;17175 P004.1436;17214 P004.1408;17394 P004.1427;17428 P004.1409;17485 P004.1442;17504 P004.1410;17570 P004.1428;17601 P004.1411;17575 P004.1437;17606 P004.1412;17625 P004.1429;17642 P004.1413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00094 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1145393) 67108864, degreeTerms% "00094 1;00095 -1;00397 -1;00559 -1;00653 -1;00702 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00095 P001.0443;00397 P001.0483;00559 P001.0482;00653 P001.0479;00702 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00094 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-818429) 67108864, degreeTerms% "00094 1;00103 -1;00313 -1;00559 -1;00549 -1;00702 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00103 P001.0443;00313 P001.0481;00549 P001.0478;00559 P001.0482;00702 P001.0480"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00094 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1681719) 67108864, degreeTerms% "00094 1;00098 -1;00372 -1;00653 -1;00549 -1;00702 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00098 P001.0443;00372 P001.0477;00549 P001.0478;00653 P001.0479;00702 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-259541) 67108864, degreeTerms% "00393 1;00397 -1;00940 -1;01519 -1;01598 -1;02344 -1;02476 -1;02902 -1;03020 -1;03463 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00397 P001.0481;00940 P001.0523;01519 P001.0524;01598 P001.0525;02344 P001.0526;02476 P001.0527;02902 P001.0528;03020 P001.0529;03463 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1052003) 67108864, degreeTerms% "00393 1;00396 -1;01134 -1;01519 -1;02106 -1;02344 -1;02600 -1;02902 -1;03217 -1;03463 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00396 P001.0481;01134 P001.0531;01519 P001.0524;02106 P001.0532;02344 P001.0526;02600 P001.0533;02902 P001.0528;03217 P001.0534;03463 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (481205) 67108864, degreeTerms% "00393 1;00395 -1;01215 -1;01598 -1;02106 -1;02344 -1;02749 -1;03020 -1;03217 -1;03463 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00395 P001.0481;01215 P001.0580;01598 P001.0525;02106 P001.0532;02344 P001.0526;02749 P001.0581;03020 P001.0529;03217 P001.0534;03463 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-65517) 8388608, degreeTerms% "00393 1;00394 -1;02005 -1;02476 -1;02600 -1;02902 -1;02749 -1;03020 -1;03217 -1;03463 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00394 P001.0481;02005 P001.0537;02476 P001.0527;02600 P001.0533;02902 P001.0528;02749 P001.0581;03020 P001.0529;03217 P001.0534;03463 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-495877) 67108864, degreeTerms% "00936 1;00940 -1;03853 -1;04149 -1;04173 -1;04663 -1;04879 -2;05732 -2;05779 -2;06909 -2;07355 -1;07948 -1;07980 -1;08196 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00940 P001.0523;03853 P001.0538;04149 P001.0539;04173 P001.0540;04663 P001.0541;04879 P001.0542;05732 P001.0543;05779 P001.0544;06909 P001.0545;04879 P001.0546;05732 P001.0547;05779 P001.0548;06909 P001.0549;07355 P001.0550;07948 P001.0551;07980 P001.0552;08196 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (218615) 16777216, degreeTerms% "00936 1;00939 -1;03991 -1;04149 -1;04583 -1;04663 -1;05531 -2;05732 -2;06709 -2;06909 -2;07748 -1;07948 -1;08106 -1;08196 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00939 P001.0523;03991 P001.0554;04149 P001.0539;04583 P001.0555;04663 P001.0541;05531 P001.0556;05732 P001.0543;06709 P001.0557;06909 P001.0545;05531 P001.0558;05732 P001.0547;06709 P001.0559;06909 P001.0549;07748 P001.0560;07948 P001.0551;08106 P001.0561;08196 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-275481) 33554432, degreeTerms% "00936 1;00938 -1;04016 -1;04173 -1;04583 -1;04663 -1;05608 -2;05779 -2;06709 -2;06909 -2;07780 -1;07980 -1;08106 -1;08196 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00938 P001.0523;04016 P001.0562;04173 P001.0540;04583 P001.0555;04663 P001.0541;05608 P001.0563;05779 P001.0544;06709 P001.0557;06909 P001.0545;05608 P001.0564;05779 P001.0548;06709 P001.0559;06909 P001.0549;07780 P001.0565;07980 P001.0552;08106 P001.0561;08196 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-547279) 67108864, degreeTerms% "00936 1;00937 -1;04815 -1;04879 -1;05531 -1;05732 -1;05608 -1;05779 -1;06709 -1;06909 -1;07245 -1;07355 -1;07748 -1;07948 -1;07780 -1;07980 -1;08106 -1;08196 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00937 P001.0566;04815 P001.0567;04879 P001.0542;05531 P001.0556;05732 P001.0543;05608 P001.0563;05779 P001.0544;06709 P001.0557;06909 P001.0545;07245 P001.0568;07355 P001.0550;07748 P001.0560;07948 P001.0551;07780 P001.0565;07980 P001.0552;08106 P001.0561;08196 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-547279) 67108864, degreeTerms% "00936 1;00937 -1;04815 -1;04879 -1;05531 -1;05732 -1;05608 -1;05779 -1;06709 -1;06909 -1;07245 -1;07355 -1;07748 -1;07948 -1;07780 -1;07980 -1;08106 -1;08196 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00937 P001.0566;04815 P001.0567;04879 P001.0542;05531 P001.0556;05732 P001.0543;05608 P001.0563;05779 P001.0544;06709 P001.0557;06909 P001.0545;07245 P001.0568;07355 P001.0550;07748 P001.0560;07948 P001.0551;07780 P001.0565;07980 P001.0552;08106 P001.0561;08196 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-365655) 67108864, degreeTerms% "03849 1;03853 -1;15951 -1;16004 -1;16008 -1;16169 -1;16207 -3;16382 -3;16389 -3;16655 -3;16845 -3;17211 -3;17217 -3;17432 -3;17506 -1;17604 -1;17609 -1;17646 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03853 P001.0538;15951 P004.1382;16004 P004.1383;16008 P004.1384;16169 P004.1385;16207 P004.1386;16382 P004.1387;16389 P004.1388;16655 P004.1389;16207 P004.1390;16382 P004.1391;16389 P004.1392;16655 P004.1393;16845 P004.1394;17211 P004.1395;17217 P004.1396;17432 P004.1397;16207 P004.1398;16382 P004.1399;16389 P004.1400;16655 P004.1401;16845 P004.1402;17211 P004.1403;17217 P004.1404;17432 P004.1405;16845 P004.1406;17211 P004.1407;17217 P004.1408;17432 P004.1409;17506 P004.1410;17604 P004.1411;17609 P004.1412;17646 P004.1413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (40395) 33554432, degreeTerms% "03849 1;03852 -1;15978 -1;16004 -1;16155 -1;16169 -1;16352 -3;16382 -3;16623 -3;16655 -3;17172 -3;17211 -3;17398 -3;17432 -3;17573 -1;17604 -1;17629 -1;17646 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03852 P001.0538;15978 P004.1414;16004 P004.1383;16155 P004.1415;16169 P004.1385;16352 P004.1416;16382 P004.1387;16623 P004.1417;16655 P004.1389;16352 P004.1418;16382 P004.1391;16623 P004.1419;16655 P004.1393;17172 P004.1420;17211 P004.1395;17398 P004.1421;17432 P004.1397;16352 P004.1422;16382 P004.1399;16623 P004.1423;16655 P004.1401;17172 P004.1424;17211 P004.1403;17398 P004.1425;17432 P004.1405;17172 P004.1426;17211 P004.1407;17398 P004.1427;17432 P004.1409;17573 P004.1428;17604 P004.1411;17629 P004.1429;17646 P004.1413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (113995) 67108864, degreeTerms% "03849 1;03851 -1;15982 -1;16008 -1;16155 -1;16169 -1;16363 -3;16389 -3;16623 -3;16655 -3;17178 -3;17217 -3;17398 -3;17432 -3;17578 -1;17609 -1;17629 -1;17646 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03851 P001.0538;15982 P004.1430;16008 P004.1384;16155 P004.1415;16169 P004.1385;16363 P004.1431;16389 P004.1388;16623 P004.1417;16655 P004.1389;16363 P004.1432;16389 P004.1392;16623 P004.1419;16655 P004.1393;17178 P004.1433;17217 P004.1396;17398 P004.1421;17432 P004.1397;16363 P004.1434;16389 P004.1400;16623 P004.1423;16655 P004.1401;17178 P004.1435;17217 P004.1404;17398 P004.1425;17432 P004.1405;17178 P004.1436;17217 P004.1408;17398 P004.1427;17432 P004.1409;17578 P004.1437;17609 P004.1412;17629 P004.1429;17646 P004.1413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_63_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (31925) 16777216, degreeTerms% "03849 1;03850 -1;16195 -1;16207 -1;16352 -1;16382 -1;16363 -1;16389 -1;16623 -1;16655 -1;16820 -2;16845 -2;17172 -2;17211 -2;17178 -2;17217 -2;17398 -2;17432 -2;17487 -1;17506 -1;17573 -1;17604 -1;17578 -1;17609 -1;17629 -1;17646 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03850 P004.1438;16195 P004.1439;16207 P004.1386;16352 P004.1416;16382 P004.1387;16363 P004.1431;16389 P004.1388;16623 P004.1417;16655 P004.1389;16820 P004.1440;16845 P004.1394;17172 P004.1420;17211 P004.1395;17178 P004.1433;17217 P004.1396;17398 P004.1421;17432 P004.1397;16820 P004.1441;16845 P004.1402;17172 P004.1424;17211 P004.1403;17178 P004.1435;17217 P004.1404;17398 P004.1425;17432 P004.1405;17487 P004.1442;17506 P004.1410;17573 P004.1428;17604 P004.1411;17578 P004.1437;17609 P004.1412;17629 P004.1429;17646 P004.1413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (31925) 16777216, degreeTerms% "03849 1;03850 -1;16195 -1;16207 -1;16352 -1;16382 -1;16363 -1;16389 -1;16623 -1;16655 -1;16820 -2;16845 -2;17172 -2;17211 -2;17178 -2;17217 -2;17398 -2;17432 -2;17487 -1;17506 -1;17573 -1;17604 -1;17578 -1;17609 -1;17629 -1;17646 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (31925) 16777216, degreeTerms% "03849 1;03850 -1;16195 -1;16207 -1;16352 -1;16382 -1;16363 -1;16389 -1;16623 -1;16655 -1;16820 -2;16845 -2;17172 -2;17211 -2;17178 -2;17217 -2;17398 -2;17432 -2;17487 -1;17506 -1;17573 -1;17604 -1;17578 -1;17609 -1;17629 -1;17646 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00418 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-760807) 33554432, degreeTerms% "00418 1;00421 -1;00956 -1;01635 -2;02371 -1;02435 -1;02944 -2;03479 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00421 P001.0481;00956 P001.0523;01635 P001.0524;01635 P001.0525;02371 P001.0526;02435 P001.0577;02944 P001.0528;02944 P001.0570;03479 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00418 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72755) 67108864, degreeTerms% "00418 1;00420 -1;01258 -1;01635 -1;02164 -1;02371 -1;02640 -1;02944 -1;03233 -1;03479 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00420 P001.0571;01258 P001.0572;01635 P001.0524;02164 P001.0532;02371 P001.0526;02640 P001.0573;02944 P001.0528;03233 P001.0534;03479 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-72755) 67108864, degreeTerms% "00418 1;00420 -1;01258 -1;01635 -1;02164 -1;02371 -1;02640 -1;02944 -1;03233 -1;03479 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00418 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1264665) 67108864, degreeTerms% "00418 1;00419 -1;01842 -1;02435 -1;02640 -2;02944 -2;03233 -1;03479 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00419 P001.0481;01842 P001.0537;02435 P001.0577;02640 P001.0573;02944 P001.0528;02640 P001.0536;02944 P001.0570;03233 P001.0534;03479 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1268643) 67108864, degreeTerms% "00952 1;00956 -1;03858 -1;04185 -2;04673 -1;04857 -1;05746 -2;06915 -1;04889 -1;05784 -2;06946 -1;07361 -1;07987 -2;08202 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00956 P001.0523;03858 P001.0538;04185 P001.0539;04185 P001.0540;04673 P001.0541;04857 P001.0578;05746 P001.0543;05746 P001.0574;06915 P001.0545;04889 P001.0601;05784 P001.0547;05784 P001.0575;06946 P001.0549;07361 P001.0550;07987 P001.0551;07987 P001.0552;08202 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (13553) 8388608, degreeTerms% "00952 1;00955 -1;04029 -1;04185 -1;04601 -1;04673 -1;05545 -1;05746 -1;06715 -1;06915 -1;05622 -1;05784 -1;06746 -1;06946 -1;07787 -1;07987 -1;08112 -1;08202 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00955 P001.0576;04029 P001.0554;04185 P001.0539;04601 P001.0555;04673 P001.0541;05545 P001.0556;05746 P001.0543;06715 P001.0557;06915 P001.0545;05622 P001.0558;05784 P001.0547;06746 P001.0559;06946 P001.0549;07787 P001.0560;07987 P001.0551;08112 P001.0561;08202 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (13553) 8388608, degreeTerms% "00952 1;00955 -1;04029 -1;04185 -1;04601 -1;04673 -1;05545 -1;05746 -1;06715 -1;06915 -1;05622 -1;05784 -1;06746 -1;06946 -1;07787 -1;07987 -1;08112 -1;08202 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-475291) 67108864, degreeTerms% "00952 1;00954 -1;04756 -1;04857 -1;05545 -2;05746 -2;06715 -1;06915 -1;07251 -1;07361 -1;07787 -2;07987 -2;08112 -1;08202 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00954 P001.0523;04756 P001.0567;04857 P001.0578;05545 P001.0556;05746 P001.0543;05545 P001.0563;05746 P001.0574;06715 P001.0557;06915 P001.0545;07251 P001.0568;07361 P001.0550;07787 P001.0560;07987 P001.0551;07787 P001.0565;07987 P001.0552;08112 P001.0561;08202 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1353449) 67108864, degreeTerms% "00952 1;00953 -1;04821 -1;04889 -1;05622 -2;05784 -2;06746 -1;06946 -1;07251 -1;07361 -1;07787 -2;07987 -2;08112 -1;08202 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00953 P001.0523;04821 P001.0579;04889 P001.0601;05622 P001.0558;05784 P001.0547;05622 P001.0564;05784 P001.0575;06746 P001.0559;06946 P001.0549;07251 P001.0568;07361 P001.0550;07787 P001.0560;07987 P001.0551;07787 P001.0565;07987 P001.0552;08112 P001.0561;08202 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1109961) 33554432, degreeTerms% "03854 1;03858 -1;15952 -1;16010 -2;16171 -1;16203 -1;16384 -2;16656 -1;16209 -2;16390 -4;16661 -2;16846 -2;17218 -4;17433 -2;16852 -1;17225 -2;17440 -1;17507 -1;17610 -2;17647 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03858 P001.0538;15952 P004.1382;16010 P004.1383;16010 P004.1384;16171 P004.1385;16203 P004.1447;16384 P004.1387;16384 P004.1443;16656 P004.1389;16209 P004.1451;16390 P004.1391;16390 P004.1444;16661 P004.1393;16846 P004.1394;17218 P004.1395;17218 P004.1396;17433 P004.1397;16209 P004.1452;16390 P004.1399;16390 P004.1445;16661 P004.1401;16846 P004.1402;17218 P004.1403;17218 P004.1404;17433 P004.1405;16852 P004.1406;17225 P004.1407;17225 P004.1408;17440 P004.1409;17507 P004.1410;17610 P004.1411;17610 P004.1412;17647 P004.1413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (143707) 8388608, degreeTerms% "03854 1;03857 -1;15984 -1;16010 -1;16158 -1;16171 -1;16354 -1;16384 -1;16624 -1;16656 -1;16365 -2;16390 -2;16629 -2;16661 -2;17179 -2;17218 -2;17399 -2;17433 -2;17186 -1;17225 -1;17406 -1;17440 -1;17579 -1;17610 -1;17630 -1;17647 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03857 P004.1446;15984 P004.1414;16010 P004.1383;16158 P004.1415;16171 P004.1385;16354 P004.1416;16384 P004.1387;16624 P004.1417;16656 P004.1389;16365 P004.1418;16390 P004.1391;16629 P004.1419;16661 P004.1393;17179 P004.1420;17218 P004.1395;17399 P004.1421;17433 P004.1397;16365 P004.1422;16390 P004.1399;16629 P004.1423;16661 P004.1401;17179 P004.1424;17218 P004.1403;17399 P004.1425;17433 P004.1405;17186 P004.1426;17225 P004.1407;17406 P004.1427;17440 P004.1409;17579 P004.1428;17610 P004.1411;17630 P004.1429;17647 P004.1413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01712
end
