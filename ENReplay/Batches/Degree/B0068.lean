module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R001
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-862705) 33554432, degreeTerms% "02488 1;02490 -1;06123 -1;07349 -1;09665 -1;10111 -1;12364 -1;12470 -1;12873 -1;13188 -1;09691 -1;10163 -1;12907 -1;13266 -1;12959 -1;13318 -1;14531 -1;14592 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02490 P003.1098;06123 P003.1099;07349 P003.1076;09665 P003.1091;10111 P003.1077;12364 P003.1100;12470 P003.1080;12873 P003.1093;13188 P003.1081;09691 P003.1101;10163 P003.1084;12907 P003.1095;13266 P003.1085;12959 P003.1102;13318 P003.1088;14531 P003.1097;14592 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-862705) 33554432, degreeTerms% "02488 1;02490 -1;06123 -1;07349 -1;09665 -1;10111 -1;12364 -1;12470 -1;12873 -1;13188 -1;09691 -1;10163 -1;12907 -1;13266 -1;12959 -1;13318 -1;14531 -1;14592 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-166241) 16777216, degreeTerms% "02488 1;02489 -1;06199 -1;07384 -1;12388 -1;12485 -1;09691 -2;10163 -2;12907 -2;13266 -2;12959 -1;13318 -1;14531 -1;14592 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02489 P003.1073;06199 P003.1103;07384 P003.1082;12388 P003.1094;12485 P003.1083;09691 P003.1101;10163 P003.1084;12907 P003.1095;13266 P003.1085;09691 P003.1104;10163 P003.1086;12907 P003.1096;13266 P003.1087;12959 P003.1102;13318 P003.1088;14531 P003.1097;14592 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-741593) 67108864, degreeTerms% "04880 1;04885 -1;16208 -1;16839 -1;16844 -2;18352 -2;21738 -1;22443 -1;16851 -1;21742 -1;18362 -2;22457 -2;22466 -1;24444 -1;24459 -1;24607 -1;24612 -2;25033 -2;25285 -1;25546 -1;24619 -1;25292 -1;25040 -2;25555 -2;25563 -1;25614 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04885 P003.1074;16208 R001.0543;16839 R001.0544;16844 R001.0545;18352 R001.0546;16844 R001.0547;18352 R001.0548;21738 R001.0549;22443 R001.0550;16851 R001.0551;21742 R001.0552;18362 R001.0553;22457 R001.0554;18362 R001.0555;22457 R001.0556;22466 R001.0557;24444 R001.0558;24459 R001.0620;24607 R001.0560;24612 R001.0561;25033 R001.0562;24612 R001.0563;25033 R001.0564;25285 R001.0565;25546 R001.0566;24619 R001.0567;25292 R001.0568;25040 R001.0569;25555 R001.0570;25040 R001.0571;25555 R001.0572;25563 R001.0573;25614 R001.0574"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (107809) 8388608, degreeTerms% "04880 1;04884 -1;16750 -1;16839 -1;18260 -2;18352 -2;22364 -1;22443 -1;21718 -1;21742 -1;22370 -2;22457 -2;24420 -1;24444 -1;24569 -1;24607 -1;24995 -2;25033 -2;25488 -1;25546 -1;25252 -1;25292 -1;25497 -2;25555 -2;25595 -1;25614 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04884 P003.1074;16750 R001.0575;16839 R001.0544;18260 R001.0576;18352 R001.0546;18260 R001.0577;18352 R001.0548;22364 R001.0578;22443 R001.0550;21718 R001.0579;21742 R001.0552;22370 R001.0580;22457 R001.0554;22370 R001.0581;22457 R001.0556;24420 R001.0582;24444 R001.0558;24569 R001.0583;24607 R001.0560;24995 R001.0584;25033 R001.0562;24995 R001.0585;25033 R001.0564;25488 R001.0586;25546 R001.0566;25252 R001.0587;25292 R001.0568;25497 R001.0588;25555 R001.0570;25497 R001.0589;25555 R001.0572;25595 R001.0590;25614 R001.0574"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-224707) 67108864, degreeTerms% "04880 1;04883 -1;16755 -1;16844 -1;18260 -1;18352 -1;21713 -1;21738 -1;22364 -1;22443 -1;18265 -1;18362 -1;22370 -1;22457 -1;22379 -1;22466 -1;24420 -1;24444 -1;24575 -1;24612 -1;24995 -1;25033 -1;25245 -1;25285 -1;25488 -1;25546 -1;25002 -1;25040 -1;25497 -1;25555 -1;25505 -1;25563 -1;25595 -1;25614 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04883 R001.0591;16755 R001.0592;16844 R001.0545;18260 R001.0576;18352 R001.0546;21713 R001.0593;21738 R001.0549;22364 R001.0578;22443 R001.0550;18265 R001.0594;18362 R001.0553;22370 R001.0580;22457 R001.0554;22379 R001.0595;22466 R001.0557;24420 R001.0582;24444 R001.0558;24575 R001.0596;24612 R001.0561;24995 R001.0584;25033 R001.0562;25245 R001.0597;25285 R001.0565;25488 R001.0586;25546 R001.0566;25002 R001.0598;25040 R001.0569;25497 R001.0588;25555 R001.0570;25505 R001.0599;25563 R001.0573;25595 R001.0590;25614 R001.0574"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-224707) 67108864, degreeTerms% "04880 1;04883 -1;16755 -1;16844 -1;18260 -1;18352 -1;21713 -1;21738 -1;22364 -1;22443 -1;18265 -1;18362 -1;22370 -1;22457 -1;22379 -1;22466 -1;24420 -1;24444 -1;24575 -1;24612 -1;24995 -1;25033 -1;25245 -1;25285 -1;25488 -1;25546 -1;25002 -1;25040 -1;25497 -1;25555 -1;25505 -1;25563 -1;25595 -1;25614 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1897) 4194304, degreeTerms% "04880 1;04882 -1;16762 -1;16851 -1;21718 -1;21742 -1;18265 -2;18362 -2;22370 -2;22457 -2;22379 -1;22466 -1;24420 -1;24444 -1;24588 -1;24619 -1;25252 -1;25292 -1;25002 -2;25040 -2;25497 -2;25555 -2;25505 -1;25563 -1;25595 -1;25614 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04882 P003.1074;16762 R001.0600;16851 R001.0551;21718 R001.0579;21742 R001.0552;18265 R001.0594;18362 R001.0553;22370 R001.0580;22457 R001.0554;18265 R001.0601;18362 R001.0555;22370 R001.0581;22457 R001.0556;22379 R001.0595;22466 R001.0557;24420 R001.0582;24444 R001.0558;24588 R001.0602;24619 R001.0567;25252 R001.0587;25292 R001.0568;25002 R001.0598;25040 R001.0569;25497 R001.0588;25555 R001.0570;25002 R001.0603;25040 R001.0571;25497 R001.0589;25555 R001.0572;25505 R001.0599;25563 R001.0573;25595 R001.0590;25614 R001.0574"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (269719) 33554432, degreeTerms% "04880 1;04881 -1;24143 -1;24459 -1;24569 -1;24607 -1;24575 -2;24612 -2;24995 -2;25033 -2;25245 -1;25285 -1;25488 -1;25546 -1;24588 -1;24619 -1;25252 -1;25292 -1;25002 -2;25040 -2;25497 -2;25555 -2;25505 -1;25563 -1;25595 -1;25614 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04881 P003.1074;24143 R001.0604;24459 R001.0620;24569 R001.0583;24607 R001.0560;24575 R001.0596;24612 R001.0561;24995 R001.0584;25033 R001.0562;24575 R001.0605;24612 R001.0563;24995 R001.0585;25033 R001.0564;25245 R001.0597;25285 R001.0565;25488 R001.0586;25546 R001.0566;24588 R001.0602;24619 R001.0567;25252 R001.0587;25292 R001.0568;25002 R001.0598;25040 R001.0569;25497 R001.0588;25555 R001.0570;25002 R001.0603;25040 R001.0571;25497 R001.0589;25555 R001.0572;25505 R001.0599;25563 R001.0573;25595 R001.0590;25614 R001.0574"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-272877) 16777216, degreeTerms% "04886 1;04889 -1;16209 -1;16852 -4;18365 -4;21745 -2;22467 -4;24445 -1;24455 -1;24614 -4;25042 -4;25294 -2;25564 -4;25615 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04889 P003.1074;16209 R001.0543;16852 R001.0544;16852 R001.0545;18365 R001.0546;16852 R001.0547;18365 R001.0548;21745 R001.0549;22467 R001.0550;16852 R001.0551;21745 R001.0552;18365 R001.0553;22467 R001.0554;18365 R001.0555;22467 R001.0556;22467 R001.0557;24445 R001.0558;24455 R001.0619;24614 R001.0560;24614 R001.0561;25042 R001.0562;24614 R001.0563;25042 R001.0564;25294 R001.0565;25564 R001.0566;24614 R001.0612;25294 R001.0568;25042 R001.0569;25564 R001.0570;25042 R001.0571;25564 R001.0572;25564 R001.0573;25615 R001.0574"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -1;16763 -1;16852 -1;18268 -2;18365 -2;22380 -3;22467 -3;21722 -1;21745 -1;24421 -1;24445 -1;24578 -1;24614 -1;25004 -2;25042 -2;25506 -3;25564 -3;25254 -1;25294 -1;25596 -1;25615 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04888 R001.0615;16763 R001.0575;16852 R001.0544;18268 R001.0576;18365 R001.0546;18268 R001.0577;18365 R001.0548;22380 R001.0578;22467 R001.0550;21722 R001.0579;21745 R001.0552;22380 R001.0580;22467 R001.0554;22380 R001.0581;22467 R001.0556;24421 R001.0582;24445 R001.0558;24578 R001.0583;24614 R001.0560;25004 R001.0584;25042 R001.0562;25004 R001.0585;25042 R001.0564;25506 R001.0586;25564 R001.0566;25254 R001.0587;25294 R001.0568;25506 R001.0588;25564 R001.0570;25506 R001.0589;25564 R001.0572;25596 R001.0590;25615 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -1;16763 -1;16852 -1;18268 -2;18365 -2;21722 -1;21745 -1;22380 -3;22467 -3;24421 -1;24445 -1;24578 -1;24614 -1;25004 -2;25042 -2;25254 -1;25294 -1;25506 -3;25564 -3;25596 -1;25615 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04888 R001.0615;16763 R001.0575;16852 R001.0544;18268 R001.0576;18365 R001.0546;18268 R001.0577;18365 R001.0548;22380 R001.0578;22467 R001.0550;21722 R001.0579;21745 R001.0552;22380 R001.0580;22467 R001.0554;22380 R001.0581;22467 R001.0556;24421 R001.0582;24445 R001.0558;24578 R001.0583;24614 R001.0560;25004 R001.0584;25042 R001.0562;25004 R001.0585;25042 R001.0564;25506 R001.0586;25564 R001.0566;25254 R001.0587;25294 R001.0568;25506 R001.0588;25564 R001.0570;25506 R001.0589;25564 R001.0572;25596 R001.0590;25615 R001.0574"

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

noncomputable def row12 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -1;16763 -1;16852 -1;18268 -2;18365 -2;21722 -1;21745 -1;22380 -3;22467 -3;24421 -1;24445 -1;24578 -1;24614 -1;25004 -2;25042 -2;25254 -1;25294 -1;25506 -3;25564 -3;25596 -1;25615 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -1;16763 -1;16852 -1;21722 -1;21745 -1;18268 -2;18365 -2;22380 -3;22467 -3;24421 -1;24445 -1;24578 -1;24614 -1;25254 -1;25294 -1;25004 -2;25042 -2;25506 -3;25564 -3;25596 -1;25615 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04888 R001.0615;16763 R001.0575;16852 R001.0544;18268 R001.0576;18365 R001.0546;18268 R001.0577;18365 R001.0548;22380 R001.0578;22467 R001.0550;21722 R001.0579;21745 R001.0552;22380 R001.0580;22467 R001.0554;22380 R001.0581;22467 R001.0556;24421 R001.0582;24445 R001.0558;24578 R001.0583;24614 R001.0560;25004 R001.0584;25042 R001.0562;25004 R001.0585;25042 R001.0564;25506 R001.0586;25564 R001.0566;25254 R001.0587;25294 R001.0568;25506 R001.0588;25564 R001.0570;25506 R001.0589;25564 R001.0572;25596 R001.0590;25615 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3501) 524288, degreeTerms% "04886 1;04887 -1;24132 -1;24455 -1;24578 -4;24614 -4;25004 -4;25042 -4;25254 -2;25294 -2;25506 -4;25564 -4;25596 -1;25615 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04887 P003.1074;24132 R001.0604;24455 R001.0619;24578 R001.0583;24614 R001.0560;24578 R001.0596;24614 R001.0561;25004 R001.0584;25042 R001.0562;24578 R001.0605;24614 R001.0563;25004 R001.0585;25042 R001.0564;25254 R001.0597;25294 R001.0565;25506 R001.0586;25564 R001.0566;24578 R001.0602;24614 R001.0612;25254 R001.0587;25294 R001.0568;25004 R001.0598;25042 R001.0569;25506 R001.0588;25564 R001.0570;25004 R001.0603;25042 R001.0571;25506 R001.0589;25564 R001.0572;25506 R001.0599;25564 R001.0573;25596 R001.0590;25615 R001.0574"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-154027) 16777216, degreeTerms% "04890 1;04894 -1;16211 -1;16853 -2;16854 -2;18367 -4;21746 -1;22469 -2;21747 -1;22471 -2;24447 -1;24459 -1;24617 -2;24619 -2;25045 -4;25297 -1;25568 -2;25298 -1;25569 -2;25617 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04894 P003.1074;16211 R001.0543;16853 R001.0544;16854 R001.0545;18367 R001.0546;16854 R001.0547;18367 R001.0548;21746 R001.0549;22469 R001.0550;16853 R001.0551;21747 R001.0552;18367 R001.0610;22471 R001.0554;18367 R001.0611;22471 R001.0556;22469 R001.0557;24447 R001.0558;24459 R001.0619;24617 R001.0560;24619 R001.0561;25045 R001.0562;24619 R001.0563;25045 R001.0564;25297 R001.0565;25568 R001.0566;24617 R001.0612;25298 R001.0568;25045 R001.0613;25569 R001.0570;25045 R001.0614;25569 R001.0572;25568 R001.0573;25617 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-103177) 33554432, degreeTerms% "04890 1;04892 -1;16764 -1;16853 -1;18270 -2;18367 -2;22382 -1;22469 -1;21724 -1;21747 -1;22384 -2;22471 -2;24423 -1;24447 -1;24581 -1;24617 -1;25007 -2;25045 -2;25510 -1;25568 -1;25258 -1;25298 -1;25511 -2;25569 -2;25598 -1;25617 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04892 R001.0615;16764 R001.0575;16853 R001.0544;18270 R001.0576;18367 R001.0546;18270 R001.0577;18367 R001.0548;22382 R001.0578;22469 R001.0550;21724 R001.0579;21747 R001.0552;22384 R001.0580;22471 R001.0554;22384 R001.0581;22471 R001.0556;24423 R001.0582;24447 R001.0558;24581 R001.0583;24617 R001.0560;25007 R001.0584;25045 R001.0562;25007 R001.0585;25045 R001.0564;25510 R001.0586;25568 R001.0566;25258 R001.0587;25298 R001.0568;25511 R001.0588;25569 R001.0570;25511 R001.0589;25569 R001.0572;25598 R001.0590;25617 R001.0574"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (104183) 67108864, degreeTerms% "04890 1;04893 -1;16766 -1;16854 -1;18270 -2;18367 -2;21723 -1;21746 -1;22382 -2;22469 -2;22384 -1;22471 -1;24423 -1;24447 -1;24583 -1;24619 -1;25007 -2;25045 -2;25257 -1;25297 -1;25510 -2;25568 -2;25511 -1;25569 -1;25598 -1;25617 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04893 R001.0591;16766 R001.0592;16854 R001.0545;18270 R001.0576;18367 R001.0546;21723 R001.0593;21746 R001.0549;22382 R001.0578;22469 R001.0550;18270 R001.0616;18367 R001.0610;22384 R001.0580;22471 R001.0554;22382 R001.0595;22469 R001.0557;24423 R001.0582;24447 R001.0558;24583 R001.0596;24619 R001.0561;25007 R001.0584;25045 R001.0562;25257 R001.0597;25297 R001.0565;25510 R001.0586;25568 R001.0566;25007 R001.0617;25045 R001.0613;25511 R001.0588;25569 R001.0570;25510 R001.0599;25568 R001.0573;25598 R001.0590;25617 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (104183) 67108864, degreeTerms% "04890 1;04893 -1;16766 -1;16854 -1;18270 -2;18367 -2;21723 -1;21746 -1;22382 -2;22469 -2;22384 -1;22471 -1;24423 -1;24447 -1;24583 -1;24619 -1;25007 -2;25045 -2;25257 -1;25297 -1;25510 -2;25568 -2;25511 -1;25569 -1;25598 -1;25617 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-103177) 33554432, degreeTerms% "04890 1;04892 -1;16764 -1;16853 -1;21724 -1;21747 -1;18270 -2;18367 -2;22384 -2;22471 -2;22382 -1;22469 -1;24423 -1;24447 -1;24581 -1;24617 -1;25258 -1;25298 -1;25007 -2;25045 -2;25511 -2;25569 -2;25510 -1;25568 -1;25598 -1;25617 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04892 R001.0615;16764 R001.0575;16853 R001.0544;18270 R001.0576;18367 R001.0546;18270 R001.0577;18367 R001.0548;22382 R001.0578;22469 R001.0550;21724 R001.0579;21747 R001.0552;22384 R001.0580;22471 R001.0554;22384 R001.0581;22471 R001.0556;24423 R001.0582;24447 R001.0558;24581 R001.0583;24617 R001.0560;25007 R001.0584;25045 R001.0562;25007 R001.0585;25045 R001.0564;25510 R001.0586;25568 R001.0566;25258 R001.0587;25298 R001.0568;25511 R001.0588;25569 R001.0570;25511 R001.0589;25569 R001.0572;25598 R001.0590;25617 R001.0574"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-100491) 8388608, degreeTerms% "04890 1;04891 -1;24135 -1;24459 -1;24581 -2;24617 -2;24583 -2;24619 -2;25007 -4;25045 -4;25257 -1;25297 -1;25510 -2;25568 -2;25258 -1;25298 -1;25511 -2;25569 -2;25598 -1;25617 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04891 P003.1074;24135 R001.0604;24459 R001.0619;24581 R001.0583;24617 R001.0560;24583 R001.0596;24619 R001.0561;25007 R001.0584;25045 R001.0562;24583 R001.0605;24619 R001.0563;25007 R001.0585;25045 R001.0564;25257 R001.0597;25297 R001.0565;25510 R001.0586;25568 R001.0566;24581 R001.0602;24617 R001.0612;25258 R001.0587;25298 R001.0568;25007 R001.0617;25045 R001.0613;25511 R001.0588;25569 R001.0570;25007 R001.0618;25045 R001.0614;25511 R001.0589;25569 R001.0572;25510 R001.0599;25568 R001.0573;25598 R001.0590;25617 R001.0574"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1046439) 67108864, degreeTerms% "02501 1;02504 -1;04899 -1;07390 -2;07406 -2;10210 -4;12500 -1;13349 -2;12510 -1;13388 -2;14596 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02504 P003.1073;04899 P003.1074;07390 P003.1075;07406 P003.1076;10210 P003.1077;07406 P003.1078;10210 P003.1079;12500 P003.1080;13349 P003.1081;07390 P003.1082;12510 P003.1083;10210 P003.1107;13388 P003.1085;10210 P003.1108;13388 P003.1087;13349 P003.1088;14596 R001.0621"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-529439) 67108864, degreeTerms% "02501 1;02502 -1;06110 -1;07390 -1;09738 -2;10210 -2;12990 -1;13349 -1;12427 -1;12510 -1;13029 -2;13388 -2;14535 -1;14596 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02502 P003.1109;06110 P003.1090;07390 P003.1075;09738 P003.1091;10210 P003.1077;09738 P003.1092;10210 P003.1079;12990 P003.1093;13349 P003.1081;12427 P003.1094;12510 P003.1083;13029 P003.1095;13388 P003.1085;13029 P003.1096;13388 P003.1087;14535 R001.0622;14596 R001.0621"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-305483) 67108864, degreeTerms% "02501 1;02503 -1;06205 -1;07406 -1;09738 -2;10210 -2;12411 -1;12500 -1;12990 -2;13349 -2;13029 -1;13388 -1;14535 -1;14596 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02503 P003.1098;06205 P003.1099;07406 P003.1076;09738 P003.1091;10210 P003.1077;12411 P003.1100;12500 P003.1080;12990 P003.1093;13349 P003.1081;09738 P003.1110;10210 P003.1107;13029 P003.1095;13388 P003.1085;12990 P003.1102;13349 P003.1088;14535 R001.0622;14596 R001.0621"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-305483) 67108864, degreeTerms% "02501 1;02503 -1;06205 -1;07406 -1;09738 -2;10210 -2;12411 -1;12500 -1;12990 -2;13349 -2;13029 -1;13388 -1;14535 -1;14596 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-529439) 67108864, degreeTerms% "02501 1;02502 -1;06110 -1;07390 -1;12427 -1;12510 -1;09738 -2;10210 -2;13029 -2;13388 -2;12990 -1;13349 -1;14535 -1;14596 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02502 P003.1109;06110 P003.1090;07390 P003.1075;09738 P003.1091;10210 P003.1077;09738 P003.1092;10210 P003.1079;12990 P003.1093;13349 P003.1081;12427 P003.1094;12510 P003.1083;13029 P003.1095;13388 P003.1085;13029 P003.1096;13388 P003.1087;14535 R001.0622;14596 R001.0621"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-251025) 16777216, degreeTerms% "04895 1;04899 -1;16212 -1;16855 -2;16858 -2;18372 -4;21748 -1;22476 -2;21750 -1;22482 -2;24453 -1;24460 -1;24623 -2;24626 -2;25053 -4;25307 -1;25583 -2;25309 -1;25585 -2;25618 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04899 P003.1074;16212 R001.0543;16855 R001.0544;16858 R001.0545;18372 R001.0546;16858 R001.0547;18372 R001.0548;21748 R001.0549;22476 R001.0550;16855 R001.0551;21750 R001.0552;18372 R001.0610;22482 R001.0554;18372 R001.0611;22482 R001.0556;22476 R001.0557;24453 R001.0558;24460 R001.0559;24623 R001.0560;24626 R001.0561;25053 R001.0562;24626 R001.0563;25053 R001.0564;25307 R001.0565;25583 R001.0566;24623 R001.0612;25309 R001.0568;25053 R001.0613;25585 R001.0570;25053 R001.0614;25585 R001.0572;25583 R001.0573;25618 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (251505) 33554432, degreeTerms% "04895 1;04897 -1;16767 -1;16855 -1;18275 -2;18372 -2;22389 -1;22476 -1;21729 -1;21750 -1;22395 -2;22482 -2;24429 -1;24453 -1;24593 -1;24623 -1;25015 -2;25053 -2;25525 -1;25583 -1;25269 -1;25309 -1;25527 -2;25585 -2;25599 -1;25618 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04897 R001.0615;16767 R001.0575;16855 R001.0544;18275 R001.0576;18372 R001.0546;18275 R001.0577;18372 R001.0548;22389 R001.0578;22476 R001.0550;21729 R001.0579;21750 R001.0552;22395 R001.0580;22482 R001.0554;22395 R001.0581;22482 R001.0556;24429 R001.0582;24453 R001.0558;24593 R001.0583;24623 R001.0560;25015 R001.0584;25053 R001.0562;25015 R001.0585;25053 R001.0564;25525 R001.0586;25583 R001.0566;25269 R001.0587;25309 R001.0568;25527 R001.0588;25585 R001.0570;25527 R001.0589;25585 R001.0572;25599 R001.0590;25618 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-47227) 16777216, degreeTerms% "04895 1;04898 -1;16772 -1;16858 -1;18275 -2;18372 -2;21726 -1;21748 -1;22389 -2;22476 -2;22395 -1;22482 -1;24429 -1;24453 -1;24598 -1;24626 -1;25015 -2;25053 -2;25267 -1;25307 -1;25525 -2;25583 -2;25527 -1;25585 -1;25599 -1;25618 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04898 R001.0591;16772 R001.0592;16858 R001.0545;18275 R001.0576;18372 R001.0546;21726 R001.0593;21748 R001.0549;22389 R001.0578;22476 R001.0550;18275 R001.0616;18372 R001.0610;22395 R001.0580;22482 R001.0554;22389 R001.0595;22476 R001.0557;24429 R001.0582;24453 R001.0558;24598 R001.0596;24626 R001.0561;25015 R001.0584;25053 R001.0562;25267 R001.0597;25307 R001.0565;25525 R001.0586;25583 R001.0566;25015 R001.0617;25053 R001.0613;25527 R001.0588;25585 R001.0570;25525 R001.0599;25583 R001.0573;25599 R001.0590;25618 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-47227) 16777216, degreeTerms% "04895 1;04898 -1;16772 -1;16858 -1;18275 -2;18372 -2;21726 -1;21748 -1;22389 -2;22476 -2;22395 -1;22482 -1;24429 -1;24453 -1;24598 -1;24626 -1;25015 -2;25053 -2;25267 -1;25307 -1;25525 -2;25583 -2;25527 -1;25585 -1;25599 -1;25618 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (251505) 33554432, degreeTerms% "04895 1;04897 -1;16767 -1;16855 -1;21729 -1;21750 -1;18275 -2;18372 -2;22395 -2;22482 -2;22389 -1;22476 -1;24429 -1;24453 -1;24593 -1;24623 -1;25269 -1;25309 -1;25015 -2;25053 -2;25527 -2;25585 -2;25525 -1;25583 -1;25599 -1;25618 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04897 R001.0615;16767 R001.0575;16855 R001.0544;18275 R001.0576;18372 R001.0546;18275 R001.0577;18372 R001.0548;22389 R001.0578;22476 R001.0550;21729 R001.0579;21750 R001.0552;22395 R001.0580;22482 R001.0554;22395 R001.0581;22482 R001.0556;24429 R001.0582;24453 R001.0558;24593 R001.0583;24623 R001.0560;25015 R001.0584;25053 R001.0562;25015 R001.0585;25053 R001.0564;25525 R001.0586;25583 R001.0566;25269 R001.0587;25309 R001.0568;25527 R001.0588;25585 R001.0570;25527 R001.0589;25585 R001.0572;25599 R001.0590;25618 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1140561) 67108864, degreeTerms% "04895 1;04896 -1;24144 -1;24460 -1;24593 -2;24623 -2;24598 -2;24626 -2;25015 -4;25053 -4;25267 -1;25307 -1;25525 -2;25583 -2;25269 -1;25309 -1;25527 -2;25585 -2;25599 -1;25618 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04896 P003.1074;24144 R001.0604;24460 R001.0559;24593 R001.0583;24623 R001.0560;24598 R001.0596;24626 R001.0561;25015 R001.0584;25053 R001.0562;24598 R001.0605;24626 R001.0563;25015 R001.0585;25053 R001.0564;25267 R001.0597;25307 R001.0565;25525 R001.0586;25583 R001.0566;24593 R001.0602;24623 R001.0612;25269 R001.0587;25309 R001.0568;25015 R001.0617;25053 R001.0613;25527 R001.0588;25585 R001.0570;25015 R001.0618;25053 R001.0614;25527 R001.0589;25585 R001.0572;25525 R001.0599;25583 R001.0573;25599 R001.0590;25618 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows04368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-494945) 67108864, degreeTerms% "02510 1;02512 -1;04903 -1;07401 -4;10215 -4;12505 -2;13362 -4;14599 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02512 P003.1073;04903 P003.1074;07401 P003.1075;07401 P003.1076;10215 P003.1077;07401 P003.1078;10215 P003.1079;12505 P003.1080;13362 P003.1081;07401 P003.1082;12505 P003.1083;10215 P003.1084;13362 P003.1085;10215 P003.1086;13362 P003.1087;13362 P003.1088;14599 R001.0621"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -1;06135 -1;07401 -1;09743 -2;10215 -2;13003 -3;13362 -3;12416 -1;12505 -1;14538 -1;14599 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02511 P003.1109;06135 P003.1090;07401 P003.1075;09743 P003.1091;10215 P003.1077;09743 P003.1092;10215 P003.1079;13003 P003.1093;13362 P003.1081;12416 P003.1094;12505 P003.1083;13003 P003.1095;13362 P003.1085;13003 P003.1096;13362 P003.1087;14538 R001.0622;14599 R001.0621"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -1;06135 -1;07401 -1;09743 -2;10215 -2;12416 -1;12505 -1;13003 -3;13362 -3;14538 -1;14599 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02511 P003.1109;06135 P003.1090;07401 P003.1075;09743 P003.1091;10215 P003.1077;09743 P003.1092;10215 P003.1079;13003 P003.1093;13362 P003.1081;12416 P003.1094;12505 P003.1083;13003 P003.1095;13362 P003.1085;13003 P003.1096;13362 P003.1087;14538 R001.0622;14599 R001.0621"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -1;06135 -1;07401 -1;09743 -2;10215 -2;12416 -1;12505 -1;13003 -3;13362 -3;14538 -1;14599 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -1;06135 -1;07401 -1;12416 -1;12505 -1;09743 -2;10215 -2;13003 -3;13362 -3;14538 -1;14599 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02511 P003.1109;06135 P003.1090;07401 P003.1075;09743 P003.1091;10215 P003.1077;09743 P003.1092;10215 P003.1079;13003 P003.1093;13362 P003.1081;12416 P003.1094;12505 P003.1083;13003 P003.1095;13362 P003.1085;13003 P003.1096;13362 P003.1087;14538 R001.0622;14599 R001.0621"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-228513) 67108864, degreeTerms% "04900 1;04903 -1;16213 -1;16857 -4;18373 -4;21749 -2;22478 -4;24454 -1;24461 -1;24625 -4;25054 -4;25308 -2;25584 -4;25619 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04903 P003.1074;16213 R001.0543;16857 R001.0544;16857 R001.0545;18373 R001.0546;16857 R001.0547;18373 R001.0548;21749 R001.0549;22478 R001.0550;16857 R001.0551;21749 R001.0552;18373 R001.0553;22478 R001.0554;18373 R001.0555;22478 R001.0556;22478 R001.0557;24454 R001.0558;24461 R001.0606;24625 R001.0560;24625 R001.0561;25054 R001.0562;24625 R001.0563;25054 R001.0564;25308 R001.0565;25584 R001.0566;24625 R001.0612;25308 R001.0568;25054 R001.0569;25584 R001.0570;25054 R001.0571;25584 R001.0572;25584 R001.0573;25619 R001.0574"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -1;16769 -1;16857 -1;18276 -2;18373 -2;22391 -3;22478 -3;21727 -1;21749 -1;24430 -1;24454 -1;24595 -1;24625 -1;25016 -2;25054 -2;25526 -3;25584 -3;25268 -1;25308 -1;25600 -1;25619 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04902 R001.0615;16769 R001.0575;16857 R001.0544;18276 R001.0576;18373 R001.0546;18276 R001.0577;18373 R001.0548;22391 R001.0578;22478 R001.0550;21727 R001.0579;21749 R001.0552;22391 R001.0580;22478 R001.0554;22391 R001.0581;22478 R001.0556;24430 R001.0582;24454 R001.0558;24595 R001.0583;24625 R001.0560;25016 R001.0584;25054 R001.0562;25016 R001.0585;25054 R001.0564;25526 R001.0586;25584 R001.0566;25268 R001.0587;25308 R001.0568;25526 R001.0588;25584 R001.0570;25526 R001.0589;25584 R001.0572;25600 R001.0590;25619 R001.0574"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -1;16769 -1;16857 -1;18276 -2;18373 -2;21727 -1;21749 -1;22391 -3;22478 -3;24430 -1;24454 -1;24595 -1;24625 -1;25016 -2;25054 -2;25268 -1;25308 -1;25526 -3;25584 -3;25600 -1;25619 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04902 R001.0615;16769 R001.0575;16857 R001.0544;18276 R001.0576;18373 R001.0546;18276 R001.0577;18373 R001.0548;22391 R001.0578;22478 R001.0550;21727 R001.0579;21749 R001.0552;22391 R001.0580;22478 R001.0554;22391 R001.0581;22478 R001.0556;24430 R001.0582;24454 R001.0558;24595 R001.0583;24625 R001.0560;25016 R001.0584;25054 R001.0562;25016 R001.0585;25054 R001.0564;25526 R001.0586;25584 R001.0566;25268 R001.0587;25308 R001.0568;25526 R001.0588;25584 R001.0570;25526 R001.0589;25584 R001.0572;25600 R001.0590;25619 R001.0574"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -1;16769 -1;16857 -1;18276 -2;18373 -2;21727 -1;21749 -1;22391 -3;22478 -3;24430 -1;24454 -1;24595 -1;24625 -1;25016 -2;25054 -2;25268 -1;25308 -1;25526 -3;25584 -3;25600 -1;25619 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -1;16769 -1;16857 -1;21727 -1;21749 -1;18276 -2;18373 -2;22391 -3;22478 -3;24430 -1;24454 -1;24595 -1;24625 -1;25268 -1;25308 -1;25016 -2;25054 -2;25526 -3;25584 -3;25600 -1;25619 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04902 R001.0615;16769 R001.0575;16857 R001.0544;18276 R001.0576;18373 R001.0546;18276 R001.0577;18373 R001.0548;22391 R001.0578;22478 R001.0550;21727 R001.0579;21749 R001.0552;22391 R001.0580;22478 R001.0554;22391 R001.0581;22478 R001.0556;24430 R001.0582;24454 R001.0558;24595 R001.0583;24625 R001.0560;25016 R001.0584;25054 R001.0562;25016 R001.0585;25054 R001.0564;25526 R001.0586;25584 R001.0566;25268 R001.0587;25308 R001.0568;25526 R001.0588;25584 R001.0570;25526 R001.0589;25584 R001.0572;25600 R001.0590;25619 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (186213) 67108864, degreeTerms% "04900 1;04901 -1;24145 -1;24461 -1;24595 -4;24625 -4;25016 -4;25054 -4;25268 -2;25308 -2;25526 -4;25584 -4;25600 -1;25619 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04901 P003.1074;24145 R001.0604;24461 R001.0606;24595 R001.0583;24625 R001.0560;24595 R001.0596;24625 R001.0561;25016 R001.0584;25054 R001.0562;24595 R001.0605;24625 R001.0563;25016 R001.0585;25054 R001.0564;25268 R001.0597;25308 R001.0565;25526 R001.0586;25584 R001.0566;24595 R001.0602;24625 R001.0612;25268 R001.0587;25308 R001.0568;25016 R001.0598;25054 R001.0569;25526 R001.0588;25584 R001.0570;25016 R001.0603;25054 R001.0571;25526 R001.0589;25584 R001.0572;25526 R001.0599;25584 R001.0573;25600 R001.0590;25619 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00085 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-197953) 67108864, degreeTerms% "00085 1;00088 -1;00297 -1;00538 -1;00603 -1;00691 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00088 P001.0603;00297 P001.0481;00538 P001.0604;00603 P001.0482;00691 P001.0602"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-197953) 67108864, degreeTerms% "00085 1;00088 -1;00297 -1;00538 -1;00603 -1;00691 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00085 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1485825) 67108864, degreeTerms% "00085 1;00086 -1;00465 -1;00603 -2;00691 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00086 P001.0443;00465 P001.0483;00603 P001.0482;00603 P001.0479;00691 P001.0602"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00456 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-71957) 33554432, degreeTerms% "00456 1;00458 -1;01180 -1;02212 -1;01670 -1;02398 -1;02733 -1;03268 -1;03066 -1;03514 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00458 P001.0571;01180 P001.0531;01670 P001.0524;02212 P001.0532;02398 P001.0526;02733 P001.0533;03066 P001.0528;03268 P001.0534;03514 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-71957) 33554432, degreeTerms% "00456 1;00458 -1;01180 -1;02212 -1;01670 -1;02398 -1;02733 -1;03268 -1;03066 -1;03514 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00456 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-42607) 8388608, degreeTerms% "00456 1;00465 -1;00992 -1;01670 -2;02398 -1;02500 -1;03066 -2;03514 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00465 P001.0481;00992 P001.0523;01670 P001.0524;01670 P001.0525;02398 P001.0526;02500 P001.0527;03066 P001.0528;03066 P001.0570;03514 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00456 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1553325) 67108864, degreeTerms% "00456 1;00457 -1;02018 -1;02733 -2;03268 -1;02500 -1;03066 -2;03514 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00457 P001.0481;02018 P001.0537;02500 P001.0527;02733 P001.0533;03066 P001.0528;02733 P001.0581;03066 P001.0570;03268 P001.0534;03514 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1166475) 67108864, degreeTerms% "00282 1;00287 -1;01117 -1;01455 -1;02041 -1;02285 -1;02560 -1;02796 -1;03097 -1;03343 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00287 P001.0481;01117 P001.0572;01455 P002.0684;02041 P001.0532;02285 P002.0685;02560 P001.0573;02796 P001.0528;03097 P001.0534;03343 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2565) 131072, degreeTerms% "00282 1;00297 -1;00885 -1;01455 -1;01533 -1;02285 -1;02428 -1;02796 -1;02932 -1;03343 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00297 P001.0481;00885 P001.0523;01455 P002.0684;01533 P001.0525;02285 P002.0685;02428 P001.0527;02796 P001.0528;02932 P001.0529;03343 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (228621) 67108864, degreeTerms% "00282 1;00284 -1;01175 -1;02041 -1;01533 -1;02285 -1;02728 -1;03097 -1;02932 -1;03343 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00284 P001.0481;01175 P001.0535;01533 P001.0525;02041 P001.0532;02285 P002.0685;02728 P001.0536;02932 P001.0529;03097 P001.0534;03343 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (906081) 67108864, degreeTerms% "00282 1;00283 -1;01962 -1;02560 -1;02428 -1;02796 -1;02728 -1;03097 -1;02932 -1;03343 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00283 P001.0481;01962 P001.0537;02428 P001.0527;02560 P001.0573;02796 P001.0528;02728 P001.0536;02932 P001.0529;03097 P001.0534;03343 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-254715) 33554432, degreeTerms% "01168 1;01171 -1;04908 -1;05266 -1;05371 -1;05909 -1;08232 -1;08395 -1;08715 -1;08973 -1;08299 -1;08841 -1;08441 -1;09051 -1;10376 -1;10659 -1;10708 -1;10894 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01171 P002.0680;04908 P002.0688;05266 P002.0654;05371 P002.0669;05909 P002.0655;08232 P002.0689;08395 P002.0658;08715 P002.0671;08973 P002.0659;08299 P002.0672;08841 P002.0662;08441 P002.0673;09051 P002.0663;10376 P002.0674;10659 P002.0666;10708 P002.0675;10894 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1537053) 67108864, degreeTerms% "01168 1;01180 -1;04001 -1;05266 -1;04276 -1;05909 -1;05583 -1;08395 -1;06510 -1;08973 -1;06191 -1;08841 -1;06636 -1;09051 -1;09668 -1;10659 -1;10249 -1;10894 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01180 P002.0680;04001 P002.0652;04276 P002.0653;05266 P002.0654;05909 P002.0655;05583 P002.0656;06510 P002.0657;08395 P002.0658;08973 P002.0659;06191 P002.0660;06636 P002.0661;08841 P002.0662;09051 P002.0663;09668 P002.0686;10249 P002.0687;10659 P002.0666;10894 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-291337) 67108864, degreeTerms% "01168 1;01175 -1;04053 -1;05371 -1;04276 -1;05909 -1;06108 -1;08715 -1;06510 -1;08973 -1;05667 -1;08441 -1;06636 -1;09051 -1;09733 -1;10708 -1;10249 -1;10894 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01175 P002.0680;04053 P002.0681;04276 P002.0653;05371 P002.0669;05909 P002.0655;06108 P002.0677;06510 P002.0657;08715 P002.0671;08973 P002.0659;05667 P002.0682;06636 P002.0661;08441 P002.0673;09051 P002.0663;09733 P002.0679;10249 P002.0687;10708 P002.0675;10894 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-139129) 67108864, degreeTerms% "01168 1;01170 -1;05111 -1;08232 -1;05583 -1;08395 -1;06108 -1;08715 -1;06510 -1;08973 -1;09575 -1;10376 -1;09668 -1;10659 -1;09733 -1;10708 -1;10249 -1;10894 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01170 P002.0680;05111 P002.0676;05583 P002.0656;06108 P002.0677;06510 P002.0657;08232 P002.0689;08395 P002.0658;08715 P002.0671;08973 P002.0659;09575 P002.0678;09668 P002.0686;09733 P002.0679;10249 P002.0687;10376 P002.0674;10659 P002.0666;10708 P002.0675;10894 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (48829) 33554432, degreeTerms% "01168 1;01169 -1;05209 -1;08299 -1;06191 -1;08841 -1;05667 -1;08441 -1;06636 -1;09051 -1;09575 -1;10376 -1;09668 -1;10659 -1;09733 -1;10708 -1;10249 -1;10894 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01169 P002.0680;05209 P002.0683;06191 P002.0660;05667 P002.0682;06636 P002.0661;08299 P002.0672;08841 P002.0662;08441 P002.0673;09051 P002.0663;09575 P002.0678;09668 P002.0686;09733 P002.0679;10249 P002.0687;10376 P002.0674;10659 P002.0666;10708 P002.0675;10894 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (124837) 67108864, degreeTerms% "01111 1;01117 -1;03970 -1;04257 -1;05217 -1;05886 -1;05492 -1;06405 -2;08340 -1;08911 -2;06071 -1;08659 -1;09613 -1;10217 -1;10624 -1;10874 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01117 P002.0651;03970 P002.0652;04257 R001.0623;05217 P002.0654;05886 R001.0624;05492 P002.0656;06405 P002.0657;08340 P002.0658;08911 P002.0659;06071 P002.0660;06405 P002.0661;08659 P002.0662;08911 P002.0663;09613 P002.0664;10217 P002.0665;10624 P002.0666;10874 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (124837) 67108864, degreeTerms% "01111 1;01117 -1;03970 -1;04257 -1;05217 -1;05886 -1;06071 -1;06405 -2;08659 -1;08911 -2;05492 -1;08340 -1;09613 -1;10217 -1;10624 -1;10874 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01117 P002.0651;03970 P002.0652;04257 R001.0623;05217 P002.0654;05886 R001.0624;05492 P002.0656;06405 P002.0657;08340 P002.0658;08911 P002.0659;06071 P002.0660;06405 P002.0661;08659 P002.0662;08911 P002.0663;09613 P002.0664;10217 P002.0665;10624 P002.0666;10874 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-708315) 67108864, degreeTerms% "01111 1;01113 -1;04907 -1;05217 -2;05886 -1;08230 -2;08340 -2;08659 -2;08911 -2;10356 -1;10624 -2;10874 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01113 P002.0651;04907 P002.0668;05217 P002.0654;05217 P002.0669;05886 R001.0624;08230 P002.0670;08340 P002.0658;08659 P002.0671;08911 P002.0659;08230 P002.0672;08659 P002.0662;08340 P002.0673;08911 P002.0663;10356 P002.0674;10624 P002.0666;10624 P002.0675;10874 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-128399) 33554432, degreeTerms% "01111 1;01112 -1;05069 -1;05492 -1;06071 -1;06405 -1;08230 -1;08340 -1;08659 -1;08911 -1;09509 -1;09613 -2;10217 -1;10356 -1;10624 -2;10874 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01112 P002.0651;05069 P002.0676;05492 P002.0656;06071 P002.0677;06405 P002.0657;08230 P002.0670;08340 P002.0658;08659 P002.0671;08911 P002.0659;09509 P002.0678;09613 P002.0664;09613 P002.0679;10217 P002.0665;10356 P002.0674;10624 P002.0666;10624 P002.0675;10874 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-128399) 33554432, degreeTerms% "01111 1;01112 -1;05069 -1;06071 -1;05492 -1;06405 -1;08230 -1;08659 -1;08340 -1;08911 -1;09509 -1;09613 -2;10217 -1;10356 -1;10624 -2;10874 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01112 P002.0651;05069 P002.0676;05492 P002.0656;06071 P002.0677;06405 P002.0657;08230 P002.0670;08340 P002.0658;08659 P002.0671;08911 P002.0659;09509 P002.0678;09613 P002.0664;09613 P002.0679;10217 P002.0665;10356 P002.0674;10624 P002.0666;10624 P002.0675;10874 P002.0667"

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

end EN.Certificate.ReplayDegreeRows.Rows04400
end
