module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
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
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (727639) 67108864, degreeTerms% "01839 1;01841 -1;05175 -1;07134 -1;06211 -1;08661 -1;08541 -1;11946 -1;09091 -1;12023 -1;09540 -1;09910 -1;12547 -1;12677 -1;12801 -1;13110 -1;12963 -1;13322 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01841 P002.0946;05175 P002.0947;06211 P002.0924;07134 P002.0939;08661 P002.0925;08541 P002.0948;09091 P002.0928;11946 P002.0941;12023 P002.0929;09540 P002.0949;12547 P002.0953;09910 P002.0943;12677 P002.0933;12801 P002.0950;12963 P002.0936;13110 P002.0945;13322 P002.0937"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (727639) 67108864, degreeTerms% "01839 1;01841 -1;05175 -1;07134 -1;06211 -1;08661 -1;08541 -1;11946 -1;09091 -1;12023 -1;09540 -1;09910 -1;12547 -1;12677 -1;12801 -1;13110 -1;12963 -1;13322 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-401633) 8388608, degreeTerms% "01839 1;01840 -1;06055 -1;07251 -1;12321 -1;12377 -1;09540 -2;09910 -2;12547 -2;12677 -2;12801 -1;13110 -1;12963 -1;13322 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01840 P002.0921;06055 P002.0951;12321 P002.0930;07251 P002.0942;12377 P002.0931;09540 P002.0949;12547 P002.0953;09910 P002.0943;12677 P002.0933;09540 P002.0952;12547 P002.0954;09910 P002.0944;12677 P002.0935;12801 P002.0950;12963 P002.0936;13110 P002.0945;13322 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-213551) 33554432, degreeTerms% "00944 1;00954 -1;03856 -1;04856 -1;04182 -2;05743 -2;04671 -1;06912 -1;04887 -1;07358 -1;05781 -2;07983 -2;06942 -1;08199 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00954 P001.0523;03856 P001.0538;04182 P001.0539;04182 P001.0540;04671 P001.0541;04856 P001.0578;05743 P001.0543;05743 P001.0574;06912 P001.0545;04887 P001.0601;05781 P001.0547;05781 P001.0575;06942 P001.0549;07358 P001.0550;07983 P001.0551;07983 P001.0552;08199 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2895153) 67108864, degreeTerms% "00944 1;00946 -1;04755 -1;04856 -1;05542 -2;05743 -2;06712 -1;06912 -1;07248 -1;07358 -1;07783 -2;07983 -2;08109 -1;08199 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00946 P001.0523;04755 P001.0567;04856 P001.0578;05542 P001.0556;05743 P001.0543;05542 P001.0563;05743 P001.0574;06712 P001.0557;06912 P001.0545;07248 P001.0568;07358 P001.0550;07783 P001.0560;07983 P001.0551;07783 P001.0565;07983 P001.0552;08109 P001.0561;08199 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-71787) 67108864, degreeTerms% "00944 1;00949 -1;04025 -1;04182 -1;05542 -1;05743 -1;04598 -1;04671 -1;06712 -1;06912 -1;05617 -1;05781 -1;07783 -1;07983 -1;06742 -1;06942 -1;08109 -1;08199 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00949 P001.0576;04025 P001.0554;04182 P001.0539;04598 P001.0555;04671 P001.0541;05542 P001.0556;05743 P001.0543;06712 P001.0557;06912 P001.0545;05617 P001.0558;05781 P001.0547;06742 P001.0559;06942 P001.0549;07783 P001.0560;07983 P001.0551;08109 P001.0561;08199 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-71787) 67108864, degreeTerms% "00944 1;00949 -1;04025 -1;04182 -1;05542 -1;05743 -1;04598 -1;04671 -1;06712 -1;06912 -1;05617 -1;05781 -1;07783 -1;07983 -1;06742 -1;06942 -1;08109 -1;08199 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3811107) 67108864, degreeTerms% "00944 1;00945 -1;04817 -1;04887 -1;07248 -1;07358 -1;05617 -2;05781 -2;07783 -2;07983 -2;06742 -1;06942 -1;08109 -1;08199 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00945 P001.0523;04817 P001.0579;04887 P001.0601;05617 P001.0558;05781 P001.0547;05617 P001.0564;05781 P001.0575;06742 P001.0559;06942 P001.0549;07248 P001.0568;07358 P001.0550;07783 P001.0560;07983 P001.0551;07783 P001.0565;07983 P001.0552;08109 P001.0561;08199 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1458969) 33554432, degreeTerms% "04751 1;04756 -1;16186 -1;16744 -1;16797 -2;18155 -2;21667 -1;21989 -1;16821 -1;21715 -1;18315 -2;22290 -2;22413 -1;24373 -1;24132 -1;24175 -1;24525 -2;24811 -2;25094 -1;25339 -1;24578 -1;25210 -1;24950 -2;25408 -2;25467 -1;25570 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04756 R001.0465;16186 R001.0466;16744 R001.0467;16797 R001.0468;18155 R001.0469;16797 R001.0470;18155 R001.0471;21667 R001.0472;21989 R001.0473;16821 R001.0474;21715 R001.0475;18315 R001.0476;22290 R001.0477;18315 R001.0478;22290 R001.0479;22413 R001.0480;24373 R001.0481;24132 R001.0482;24175 R001.0483;24525 R001.0484;24811 R001.0485;24525 R001.0486;24811 R001.0487;25094 R001.0488;25339 R001.0489;24578 R001.0490;25210 R001.0491;24950 R001.0492;25408 R001.0493;24950 R001.0494;25408 R001.0495;25467 R001.0496;25570 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (431903) 16777216, degreeTerms% "04751 1;04755 -1;16398 -1;16744 -1;18019 -2;18155 -2;21927 -1;21989 -1;21692 -1;21715 -1;22190 -2;22290 -2;24325 -1;24373 -1;22079 -1;24175 -1;24756 -2;24811 -2;25310 -1;25339 -1;25164 -1;25210 -1;25372 -2;25408 -2;25512 -1;25570 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04755 R001.0465;16398 R001.0498;16744 R001.0467;18019 R001.0499;18155 R001.0469;18019 R001.0500;18155 R001.0471;21927 R001.0501;21989 R001.0473;21692 R001.0502;21715 R001.0475;22190 R001.0503;22290 R001.0477;22190 R001.0504;22290 R001.0479;24325 R001.0505;24373 R001.0481;22079 R001.0506;24175 R001.0483;24756 R001.0507;24811 R001.0485;24756 R001.0508;24811 R001.0487;25310 R001.0509;25339 R001.0489;25164 R001.0510;25210 R001.0491;25372 R001.0511;25408 R001.0493;25372 R001.0512;25408 R001.0495;25512 R001.0513;25570 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (846993) 33554432, degreeTerms% "04751 1;04754 -1;16701 -1;16797 -1;18019 -1;18155 -1;21643 -1;21667 -1;21927 -1;21989 -1;18224 -1;18315 -1;22190 -1;22290 -1;22335 -1;22413 -1;24325 -1;24373 -1;24488 -1;24525 -1;24756 -1;24811 -1;25055 -1;25094 -1;25310 -1;25339 -1;24895 -1;24950 -1;25372 -1;25408 -1;25438 -1;25467 -1;25512 -1;25570 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04754 R001.0514;16701 R001.0515;16797 R001.0468;18019 R001.0499;18155 R001.0469;21643 R001.0516;21667 R001.0472;21927 R001.0501;21989 R001.0473;18224 R001.0517;18315 R001.0476;22190 R001.0503;22290 R001.0477;22335 R001.0518;22413 R001.0480;24325 R001.0505;24373 R001.0481;24488 R001.0519;24525 R001.0484;24756 R001.0507;24811 R001.0485;25055 R001.0520;25094 R001.0488;25310 R001.0509;25339 R001.0489;24895 R001.0521;24950 R001.0492;25372 R001.0511;25408 R001.0493;25438 R001.0522;25467 R001.0496;25512 R001.0513;25570 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (846993) 33554432, degreeTerms% "04751 1;04754 -1;16701 -1;16797 -1;18019 -1;18155 -1;21643 -1;21667 -1;21927 -1;21989 -1;18224 -1;18315 -1;22190 -1;22290 -1;22335 -1;22413 -1;24325 -1;24373 -1;24488 -1;24525 -1;24756 -1;24811 -1;25055 -1;25094 -1;25310 -1;25339 -1;24895 -1;24950 -1;25372 -1;25408 -1;25438 -1;25467 -1;25512 -1;25570 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2991329) 67108864, degreeTerms% "04751 1;04753 -1;16729 -1;16821 -1;21692 -1;21715 -1;18224 -2;18315 -2;22190 -2;22290 -2;22335 -1;22413 -1;24325 -1;24373 -1;24549 -1;24578 -1;25164 -1;25210 -1;24895 -2;24950 -2;25372 -2;25408 -2;25438 -1;25467 -1;25512 -1;25570 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04753 R001.0465;16729 R001.0523;16821 R001.0474;21692 R001.0502;21715 R001.0475;18224 R001.0517;18315 R001.0476;22190 R001.0503;22290 R001.0477;18224 R001.0524;18315 R001.0478;22190 R001.0504;22290 R001.0479;22335 R001.0518;22413 R001.0480;24325 R001.0505;24373 R001.0481;24549 R001.0525;24578 R001.0490;25164 R001.0510;25210 R001.0491;24895 R001.0521;24950 R001.0492;25372 R001.0511;25408 R001.0493;24895 R001.0526;24950 R001.0494;25372 R001.0512;25408 R001.0495;25438 R001.0522;25467 R001.0496;25512 R001.0513;25570 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5304849) 67108864, degreeTerms% "04751 1;04752 -1;21752 -1;24132 -1;22079 -1;24175 -1;24488 -2;24525 -2;24756 -2;24811 -2;25055 -1;25094 -1;25310 -1;25339 -1;24549 -1;24578 -1;25164 -1;25210 -1;24895 -2;24950 -2;25372 -2;25408 -2;25438 -1;25467 -1;25512 -1;25570 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04752 R001.0465;21752 R001.0527;24132 R001.0482;22079 R001.0506;24175 R001.0483;24488 R001.0519;24525 R001.0484;24756 R001.0507;24811 R001.0485;24488 R001.0528;24525 R001.0486;24756 R001.0508;24811 R001.0487;25055 R001.0520;25094 R001.0488;25310 R001.0509;25339 R001.0489;24549 R001.0525;24578 R001.0490;25164 R001.0510;25210 R001.0491;24895 R001.0521;24950 R001.0492;25372 R001.0511;25408 R001.0493;24895 R001.0526;24950 R001.0494;25372 R001.0512;25408 R001.0495;25438 R001.0522;25467 R001.0496;25512 R001.0513;25570 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (306733) 16777216, degreeTerms% "00349 1;00359 -1;00921 -1;02447 -1;01495 -1;02836 -1;01573 -1;02955 -1;02320 -1;03388 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00359 P001.0481;00921 P001.0523;01495 P001.0524;01573 P001.0525;02320 P001.0526;02447 P001.0527;02836 P001.0528;02955 P001.0529;03388 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-382363) 67108864, degreeTerms% "00349 1;00350 -1;01883 -1;02447 -1;02582 -1;02836 -1;02658 -1;02955 -1;03142 -1;03388 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00350 P001.0481;01883 P001.0537;02447 P001.0527;02582 P001.0573;02836 P001.0528;02658 P001.0536;02955 P001.0529;03142 P001.0534;03388 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-162499) 67108864, degreeTerms% "00349 1;00355 -1;01157 -1;01495 -1;02582 -1;02836 -1;02081 -1;02320 -1;03142 -1;03388 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00355 P001.0481;01157 P001.0572;01495 P001.0524;02081 P001.0532;02320 P001.0526;02582 P001.0573;02836 P001.0528;03142 P001.0534;03388 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2220555) 67108864, degreeTerms% "00349 1;00352 -1;01199 -1;01573 -1;02658 -1;02955 -1;02081 -1;02320 -1;03142 -1;03388 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00352 P001.0481;01199 P001.0535;01573 P001.0525;02081 P001.0532;02320 P001.0526;02658 P001.0536;02955 P001.0529;03142 P001.0534;03388 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2005821) 67108864, degreeTerms% "01874 1;01878 -1;04763 -1;06092 -1;07108 -1;08682 -1;07141 -1;08696 -1;11957 -1;12047 -1;07232 -1;12347 -1;09819 -1;12606 -1;09917 -1;12684 -1;13074 -1;13335 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01878 P002.0921;04763 P002.0938;06092 P002.0923;07108 P002.0939;08682 P002.0925;07141 P002.0940;08696 P002.0927;11957 P002.0941;12047 P002.0929;07232 P002.0942;12347 P002.0931;09819 P002.0943;12606 P002.0933;09917 P002.0944;12684 P002.0935;13074 P002.0945;13335 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4777749) 67108864, degreeTerms% "01874 1;01883 -1;04507 -1;06092 -1;06232 -1;08682 -1;06253 -1;08696 -1;09114 -1;12047 -1;12297 -1;12347 -1;12527 -1;12606 -1;12555 -1;12684 -1;12976 -1;13335 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01883 P002.0921;04507 P002.0922;06092 P002.0923;06232 P002.0924;08682 P002.0925;06253 P002.0926;08696 P002.0927;09114 P002.0928;12047 P002.0929;12297 P002.0955;12347 P002.0931;12527 P002.0932;12606 P002.0933;12555 P002.0934;12684 P002.0935;12976 P002.0936;13335 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (475251) 67108864, degreeTerms% "01874 1;01877 -1;05091 -1;07108 -1;06232 -1;08682 -1;08559 -1;11957 -1;09114 -1;12047 -1;09519 -1;09819 -1;12527 -1;12606 -1;12765 -1;13074 -1;12976 -1;13335 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01877 P002.0921;05091 P002.0947;06232 P002.0924;07108 P002.0939;08682 P002.0925;08559 P002.0948;09114 P002.0928;11957 P002.0941;12047 P002.0929;09519 P002.0949;12527 P002.0932;09819 P002.0943;12606 P002.0933;12765 P002.0950;12976 P002.0936;13074 P002.0945;13335 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-665013) 67108864, degreeTerms% "01874 1;01876 -1;05189 -1;07141 -1;06253 -1;08696 -1;08559 -1;11957 -1;09114 -1;12047 -1;09547 -1;09917 -1;12555 -1;12684 -1;12765 -1;13074 -1;12976 -1;13335 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01876 P002.0921;05189 P002.0956;06253 P002.0926;07141 P002.0940;08696 P002.0927;08559 P002.0948;09114 P002.0928;11957 P002.0941;12047 P002.0929;09547 P002.0952;12555 P002.0934;09917 P002.0944;12684 P002.0935;12765 P002.0950;12976 P002.0936;13074 P002.0945;13335 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1151273) 16777216, degreeTerms% "01874 1;01875 -1;06042 -1;07232 -1;12297 -1;12347 -1;09519 -1;09819 -1;12527 -1;12606 -1;09547 -1;09917 -1;12555 -1;12684 -1;12765 -1;13074 -1;12976 -1;13335 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01875 P002.0921;06042 P002.0951;12297 P002.0955;07232 P002.0942;12347 P002.0931;09519 P002.0949;12527 P002.0932;09819 P002.0943;12606 P002.0933;09547 P002.0952;12555 P002.0934;09917 P002.0944;12684 P002.0935;12765 P002.0950;12976 P002.0936;13074 P002.0945;13335 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (125569) 16777216, degreeTerms% "00907 1;00921 -1;03845 -1;04861 -1;04140 -1;05701 -1;04163 -1;05749 -1;04654 -1;06870 -1;04869 -1;07338 -1;05713 -1;07925 -1;05753 -1;07957 -1;06876 -1;08170 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00921 P001.0523;03845 P001.0538;04140 P001.0539;04163 P001.0540;04654 P001.0541;04861 P001.0542;05701 P001.0543;05749 P001.0544;06870 P001.0545;04869 P001.0546;05713 P001.0547;05753 P001.0548;06876 P001.0549;07338 P001.0550;07925 P001.0551;07957 P001.0552;08170 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (343887) 16777216, degreeTerms% "00907 1;00909 -1;04762 -1;04861 -1;05500 -1;05701 -1;05549 -1;05749 -1;06670 -1;06870 -1;07228 -1;07338 -1;07725 -1;07925 -1;07757 -1;07957 -1;08080 -1;08170 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00909 P001.0523;04762 P001.0567;04861 P001.0542;05500 P001.0556;05701 P001.0543;05549 P001.0563;05749 P001.0544;06670 P001.0557;06870 P001.0545;07228 P001.0568;07338 P001.0550;07725 P001.0560;07925 P001.0551;07757 P001.0565;07957 P001.0552;08080 P001.0561;08170 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-657251) 33554432, degreeTerms% "00907 1;00916 -1;03981 -1;04140 -1;05500 -1;05701 -1;04573 -1;04654 -1;06670 -1;06870 -1;05512 -1;05713 -1;07725 -1;07925 -1;06676 -1;06876 -1;08080 -1;08170 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00916 P001.0523;03981 P001.0554;04140 P001.0539;04573 P001.0555;04654 P001.0541;05500 P001.0556;05701 P001.0543;06670 P001.0557;06870 P001.0545;05512 P001.0558;05713 P001.0547;06676 P001.0559;06876 P001.0549;07725 P001.0560;07925 P001.0551;08080 P001.0561;08170 P001.0553"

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (727809) 67108864, degreeTerms% "00907 1;00912 -1;04006 -1;04163 -1;05549 -1;05749 -1;04573 -1;04654 -1;06670 -1;06870 -1;05589 -1;05753 -1;07757 -1;07957 -1;06676 -1;06876 -1;08080 -1;08170 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00912 P001.0523;04006 P001.0562;04163 P001.0540;04573 P001.0555;04654 P001.0541;05549 P001.0563;05749 P001.0544;06670 P001.0557;06870 P001.0545;05589 P001.0564;05753 P001.0548;06676 P001.0559;06876 P001.0549;07757 P001.0565;07957 P001.0552;08080 P001.0561;08170 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3215541) 67108864, degreeTerms% "00907 1;00908 -1;04796 -1;04869 -1;07228 -1;07338 -1;05512 -1;05713 -1;07725 -1;07925 -1;05589 -1;05753 -1;07757 -1;07957 -1;06676 -1;06876 -1;08080 -1;08170 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00908 P001.0523;04796 P001.0579;04869 P001.0546;05512 P001.0558;05713 P001.0547;05589 P001.0564;05753 P001.0548;06676 P001.0559;06876 P001.0549;07228 P001.0568;07338 P001.0550;07725 P001.0560;07925 P001.0551;07757 P001.0565;07957 P001.0552;08080 P001.0561;08170 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-207465) 8388608, degreeTerms% "04757 1;04763 -1;16187 -1;16745 -1;16792 -1;18156 -1;16798 -1;18158 -1;21668 -1;21991 -1;16817 -1;21709 -1;18300 -1;22273 -1;18316 -1;22291 -1;22406 -1;24374 -1;24134 -1;24179 -1;24518 -1;24812 -1;24526 -1;24813 -1;25095 -1;25340 -1;24572 -1;25202 -1;24942 -1;25399 -1;24951 -1;25409 -1;25459 -1;25571 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04763 R001.0465;16187 R001.0466;16745 R001.0467;16792 R001.0468;18156 R001.0469;16798 R001.0470;18158 R001.0471;21668 R001.0472;21991 R001.0473;16817 R001.0474;21709 R001.0475;18300 R001.0476;22273 R001.0477;18316 R001.0478;22291 R001.0479;22406 R001.0480;24374 R001.0481;24134 R001.0529;24179 R001.0483;24518 R001.0484;24812 R001.0485;24526 R001.0530;24813 R001.0487;25095 R001.0488;25340 R001.0489;24572 R001.0490;25202 R001.0491;24942 R001.0492;25399 R001.0493;24951 R001.0494;25409 R001.0495;25459 R001.0496;25571 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (152851) 67108864, degreeTerms% "04757 1;04762 -1;16400 -1;16745 -1;18020 -1;18156 -1;18021 -1;18158 -1;21928 -1;21991 -1;21686 -1;21709 -1;22182 -1;22273 -1;22191 -1;22291 -1;24326 -1;24374 -1;22084 -1;24179 -1;24757 -1;24812 -1;24758 -1;24813 -1;25311 -1;25340 -1;25156 -1;25202 -1;25363 -1;25399 -1;25373 -1;25409 -1;25513 -1;25571 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04762 R001.0465;16400 R001.0498;16745 R001.0467;18020 R001.0499;18156 R001.0469;18021 R001.0500;18158 R001.0471;21928 R001.0501;21991 R001.0473;21686 R001.0502;21709 R001.0475;22182 R001.0503;22273 R001.0477;22191 R001.0504;22291 R001.0479;24326 R001.0505;24374 R001.0481;22084 R001.0506;24179 R001.0483;24757 R001.0507;24812 R001.0485;24758 R001.0508;24813 R001.0487;25311 R001.0509;25340 R001.0489;25156 R001.0510;25202 R001.0491;25363 R001.0511;25399 R001.0493;25373 R001.0512;25409 R001.0495;25513 R001.0513;25571 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1088077) 67108864, degreeTerms% "04757 1;04761 -1;16695 -1;16792 -1;18020 -1;18156 -1;21644 -1;21668 -1;21928 -1;21991 -1;18217 -1;18300 -1;22182 -1;22273 -1;22328 -1;22406 -1;24326 -1;24374 -1;24481 -1;24518 -1;24757 -1;24812 -1;25056 -1;25095 -1;25311 -1;25340 -1;24887 -1;24942 -1;25363 -1;25399 -1;25430 -1;25459 -1;25513 -1;25571 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04761 R001.0465;16695 R001.0515;16792 R001.0468;18020 R001.0499;18156 R001.0469;21644 R001.0516;21668 R001.0472;21928 R001.0501;21991 R001.0473;18217 R001.0517;18300 R001.0476;22182 R001.0503;22273 R001.0477;22328 R001.0518;22406 R001.0480;24326 R001.0505;24374 R001.0481;24481 R001.0519;24518 R001.0484;24757 R001.0507;24812 R001.0485;25056 R001.0520;25095 R001.0488;25311 R001.0509;25340 R001.0489;24887 R001.0521;24942 R001.0492;25363 R001.0511;25399 R001.0493;25430 R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-19595) 33554432, degreeTerms% "04757 1;04760 -1;16702 -1;16798 -1;18021 -1;18158 -1;21644 -1;21668 -1;21928 -1;21991 -1;18225 -1;18316 -1;22191 -1;22291 -1;22328 -1;22406 -1;24326 -1;24374 -1;24490 -1;24526 -1;24758 -1;24813 -1;25056 -1;25095 -1;25311 -1;25340 -1;24896 -1;24951 -1;25373 -1;25409 -1;25430 -1;25459 -1;25513 -1;25571 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04760 R001.0465;16702 R001.0531;16798 R001.0470;18021 R001.0500;18158 R001.0471;21644 R001.0516;21668 R001.0472;21928 R001.0501;21991 R001.0473;18225 R001.0524;18316 R001.0478;22191 R001.0504;22291 R001.0479;22328 R001.0518;22406 R001.0480;24326 R001.0505;24374 R001.0481;24490 R001.0528;24526 R001.0530;24758 R001.0508;24813 R001.0487;25056 R001.0520;25095 R001.0488;25311 R001.0509;25340 R001.0489;24896 R001.0526;24951 R001.0494;25373 R001.0512;25409 R001.0495;25430 R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2053931) 67108864, degreeTerms% "04757 1;04759 -1;16724 -1;16817 -1;21686 -1;21709 -1;18217 -1;18300 -1;22182 -1;22273 -1;18225 -1;18316 -1;22191 -1;22291 -1;22328 -1;22406 -1;24326 -1;24374 -1;24545 -1;24572 -1;25156 -1;25202 -1;24887 -1;24942 -1;25363 -1;25399 -1;24896 -1;24951 -1;25373 -1;25409 -1;25430 -1;25459 -1;25513 -1;25571 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04759 R001.0465;16724 R001.0523;16817 R001.0474;21686 R001.0502;21709 R001.0475;18217 R001.0517;18300 R001.0476;22182 R001.0503;22273 R001.0477;18225 R001.0524;18316 R001.0478;22191 R001.0504;22291 R001.0479;22328 R001.0518;22406 R001.0480;24326 R001.0505;24374 R001.0481;24545 R001.0525;24572 R001.0490;25156 R001.0510;25202 R001.0491;24887 R001.0521;24942 R001.0492;25363 R001.0511;25399 R001.0493;24896 R001.0526;24951 R001.0494;25373 R001.0512;25409 R001.0495;25430 R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4479981) 67108864, degreeTerms% "04757 1;04758 -1;21756 -1;24134 -1;22084 -1;24179 -1;24481 -1;24518 -1;24757 -1;24812 -1;24490 -1;24526 -1;24758 -1;24813 -1;25056 -1;25095 -1;25311 -1;25340 -1;24545 -1;24572 -1;25156 -1;25202 -1;24887 -1;24942 -1;25363 -1;25399 -1;24896 -1;24951 -1;25373 -1;25409 -1;25430 -1;25459 -1;25513 -1;25571 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04758 R001.0465;21756 R001.0527;24134 R001.0529;22084 R001.0506;24179 R001.0483;24481 R001.0519;24518 R001.0484;24757 R001.0507;24812 R001.0485;24490 R001.0528;24526 R001.0530;24758 R001.0508;24813 R001.0487;25056 R001.0520;25095 R001.0488;25311 R001.0509;25340 R001.0489;24545 R001.0525;24572 R001.0490;25156 R001.0510;25202 R001.0491;24887 R001.0521;24942 R001.0492;25363 R001.0511;25399 R001.0493;24896 R001.0526;24951 R001.0494;25373 R001.0512;25409 R001.0495;25430 R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (153213) 16777216, degreeTerms% "00958 1;00966 -1;03861 -1;04872 -1;04187 -2;05755 -2;04675 -1;06918 -1;04869 -1;07363 -1;05753 -2;07989 -2;06917 -1;08204 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00966 P001.0523;03861 P001.0538;04187 P001.0539;04187 P001.0540;04675 P001.0541;04869 P001.0578;05753 P001.0543;05753 P001.0574;06917 P001.0545;04872 P001.0601;05755 P001.0547;05755 P001.0575;06918 P001.0549;07363 P001.0550;07989 P001.0551;07989 P001.0552;08204 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1227409) 67108864, degreeTerms% "00958 1;00959 -1;04768 -1;04872 -1;05556 -2;05755 -2;06718 -1;06918 -1;07253 -1;07363 -1;07789 -2;07989 -2;08114 -1;08204 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00959 P001.0523;04768 P001.0579;04872 P001.0601;05556 P001.0558;05755 P001.0547;05556 P001.0564;05755 P001.0575;06718 P001.0559;06918 P001.0549;07253 P001.0568;07363 P001.0550;07789 P001.0560;07989 P001.0551;07789 P001.0565;07989 P001.0552;08114 P001.0561;08204 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6101) 4194304, degreeTerms% "00958 1;00962 -1;04031 -1;04187 -1;05556 -1;05755 -1;04603 -1;04675 -1;06718 -1;06918 -1;05554 -1;05753 -1;07789 -1;07989 -1;06717 -1;06917 -1;08114 -1;08204 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00962 P001.0576;04031 P001.0554;04187 P001.0539;04603 P001.0555;04675 P001.0541;05554 P001.0556;05753 P001.0543;06717 P001.0557;06917 P001.0545;05556 P001.0558;05755 P001.0547;06718 P001.0559;06918 P001.0549;07789 P001.0560;07989 P001.0551;08114 P001.0561;08204 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6101) 4194304, degreeTerms% "00958 1;00962 -1;04031 -1;04187 -1;05556 -1;05755 -1;04603 -1;04675 -1;06718 -1;06918 -1;05554 -1;05753 -1;07789 -1;07989 -1;06717 -1;06917 -1;08114 -1;08204 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3435697) 67108864, degreeTerms% "00958 1;00960 -1;04765 -1;04869 -1;07253 -1;07363 -1;05554 -2;05753 -2;07789 -2;07989 -2;06717 -1;06917 -1;08114 -1;08204 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00960 P001.0523;04765 P001.0567;04869 P001.0578;05554 P001.0556;05753 P001.0543;05554 P001.0563;05753 P001.0574;06717 P001.0557;06917 P001.0545;07253 P001.0568;07363 P001.0550;07789 P001.0560;07989 P001.0551;07789 P001.0565;07989 P001.0552;08114 P001.0561;08204 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-393273) 16777216, degreeTerms% "04764 1;04769 -1;16188 -1;16747 -1;16799 -2;18159 -2;21669 -1;21992 -1;16823 -1;21717 -1;18317 -2;22292 -2;22414 -1;24375 -1;24134 -1;24180 -1;24526 -2;24814 -2;25096 -1;25341 -1;24579 -1;25211 -1;24952 -2;25410 -2;25468 -1;25572 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04769 R001.0465;16188 R001.0466;16747 R001.0467;16799 R001.0468;18159 R001.0469;16799 R001.0470;18159 R001.0471;21669 R001.0472;21992 R001.0473;16823 R001.0474;21717 R001.0475;18317 R001.0476;22292 R001.0477;18317 R001.0478;22292 R001.0479;22414 R001.0480;24375 R001.0481;24134 R001.0482;24180 R001.0483;24526 R001.0484;24814 R001.0485;24526 R001.0486;24814 R001.0487;25096 R001.0488;25341 R001.0489;24579 R001.0490;25211 R001.0491;24952 R001.0492;25410 R001.0493;24952 R001.0494;25410 R001.0495;25468 R001.0496;25572 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1136407) 67108864, degreeTerms% "04764 1;04768 -1;16401 -1;16747 -1;18022 -2;18159 -2;21929 -1;21992 -1;21693 -1;21717 -1;22192 -2;22292 -2;24327 -1;24375 -1;22082 -1;24180 -1;24759 -2;24814 -2;25312 -1;25341 -1;25165 -1;25211 -1;25374 -2;25410 -2;25514 -1;25572 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04768 R001.0465;16401 R001.0498;16747 R001.0467;18022 R001.0499;18159 R001.0469;18022 R001.0500;18159 R001.0471;21929 R001.0501;21992 R001.0473;21693 R001.0502;21717 R001.0475;22192 R001.0503;22292 R001.0477;22192 R001.0504;22292 R001.0479;24327 R001.0505;24375 R001.0481;22082 R001.0506;24180 R001.0483;24759 R001.0507;24814 R001.0485;24759 R001.0508;24814 R001.0487;25312 R001.0509;25341 R001.0489;25165 R001.0510;25211 R001.0491;25374 R001.0511;25410 R001.0493;25374 R001.0512;25410 R001.0495;25514 R001.0513;25572 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (340627) 16777216, degreeTerms% "04764 1;04767 -1;16703 -1;16799 -1;18022 -1;18159 -1;21645 -1;21669 -1;21929 -1;21992 -1;18226 -1;18317 -1;22192 -1;22292 -1;22336 -1;22414 -1;24327 -1;24375 -1;24489 -1;24526 -1;24759 -1;24814 -1;25057 -1;25096 -1;25312 -1;25341 -1;24897 -1;24952 -1;25374 -1;25410 -1;25439 -1;25468 -1;25514 -1;25572 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04767 R001.0514;16703 R001.0515;16799 R001.0468;18022 R001.0499;18159 R001.0469;21645 R001.0516;21669 R001.0472;21929 R001.0501;21992 R001.0473;18226 R001.0517;18317 R001.0476;22192 R001.0503;22292 R001.0477;22336 R001.0518;22414 R001.0480;24327 R001.0505;24375 R001.0481;24489 R001.0519;24526 R001.0484;24759 R001.0507;24814 R001.0485;25057 R001.0520;25096 R001.0488;25312 R001.0509;25341 R001.0489;24897 R001.0521;24952 R001.0492;25374 R001.0511;25410 R001.0493;25439 R001.0522;25468 R001.0496;25514 R001.0513;25572 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (340627) 16777216, degreeTerms% "04764 1;04767 -1;16703 -1;16799 -1;18022 -1;18159 -1;21645 -1;21669 -1;21929 -1;21992 -1;18226 -1;18317 -1;22192 -1;22292 -1;22336 -1;22414 -1;24327 -1;24375 -1;24489 -1;24526 -1;24759 -1;24814 -1;25057 -1;25096 -1;25312 -1;25341 -1;24897 -1;24952 -1;25374 -1;25410 -1;25439 -1;25468 -1;25514 -1;25572 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2146013) 33554432, degreeTerms% "04764 1;04766 -1;16730 -1;16823 -1;21693 -1;21717 -1;18226 -2;18317 -2;22192 -2;22292 -2;22336 -1;22414 -1;24327 -1;24375 -1;24550 -1;24579 -1;25165 -1;25211 -1;24897 -2;24952 -2;25374 -2;25410 -2;25439 -1;25468 -1;25514 -1;25572 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04766 R001.0465;16730 R001.0523;16823 R001.0474;21693 R001.0502;21717 R001.0475;18226 R001.0517;18317 R001.0476;22192 R001.0503;22292 R001.0477;18226 R001.0524;18317 R001.0478;22192 R001.0504;22292 R001.0479;22336 R001.0518;22414 R001.0480;24327 R001.0505;24375 R001.0481;24550 R001.0532;24579 R001.0490;25165 R001.0510;25211 R001.0491;24897 R001.0521;24952 R001.0492;25374 R001.0511;25410 R001.0493;24897 R001.0526;24952 R001.0494;25374 R001.0512;25410 R001.0495;25439 R001.0522;25468 R001.0496;25514 R001.0513;25572 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3877305) 67108864, degreeTerms% "04764 1;04765 -1;21754 -1;24134 -1;22082 -1;24180 -1;24489 -2;24526 -2;24759 -2;24814 -2;25057 -1;25096 -1;25312 -1;25341 -1;24550 -1;24579 -1;25165 -1;25211 -1;24897 -2;24952 -2;25374 -2;25410 -2;25439 -1;25468 -1;25514 -1;25572 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04765 R001.0465;21754 R001.0527;24134 R001.0482;22082 R001.0506;24180 R001.0483;24489 R001.0519;24526 R001.0484;24759 R001.0507;24814 R001.0485;24489 R001.0528;24526 R001.0486;24759 R001.0508;24814 R001.0487;25057 R001.0520;25096 R001.0488;25312 R001.0509;25341 R001.0489;24550 R001.0532;24579 R001.0490;25165 R001.0510;25211 R001.0491;24897 R001.0521;24952 R001.0492;25374 R001.0511;25410 R001.0493;24897 R001.0526;24952 R001.0494;25374 R001.0512;25410 R001.0495;25439 R001.0522;25468 R001.0496;25514 R001.0513;25572 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-87061) 8388608, degreeTerms% "01855 1;01858 -1;04775 -1;06085 -1;07154 -2;08675 -2;11951 -1;12034 -1;07262 -1;12400 -1;09945 -2;12709 -2;13120 -1;13328 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01858 P002.0921;04775 P002.0938;06085 P002.0923;07154 P002.0939;08675 P002.0925;07154 P002.0940;08675 P002.0927;11951 P002.0941;12034 P002.0929;07262 P002.0942;12400 P002.0931;09945 P002.0943;12709 P002.0933;09945 P002.0944;12709 P002.0935;13120 P002.0945;13328 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1921885) 33554432, degreeTerms% "01855 1;01862 -1;04501 -1;06085 -1;06225 -2;08675 -2;09102 -1;12034 -1;12295 -1;12400 -1;12552 -2;12709 -2;12969 -1;13328 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01862 P002.0921;04501 P002.0922;06085 P002.0923;06225 P002.0924;08675 P002.0925;06225 P002.0926;08675 P002.0927;09102 P002.0928;12034 P002.0929;12295 P002.0930;12400 P002.0931;12552 P002.0953;12709 P002.0933;12552 P002.0954;12709 P002.0935;12969 P002.0936;13328 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-27869) 4194304, degreeTerms% "01855 1;01857 -1;05182 -1;07154 -1;06225 -1;08675 -1;08547 -1;11951 -1;09102 -1;12034 -1;09573 -1;09945 -1;12552 -1;12709 -1;12811 -1;13120 -1;12969 -1;13328 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01857 P002.0946;05182 P002.0947;06225 P002.0924;07154 P002.0939;08675 P002.0925;08547 P002.0948;09102 P002.0928;11951 P002.0941;12034 P002.0929;09573 P002.0949;12552 P002.0953;09945 P002.0943;12709 P002.0933;12811 P002.0950;12969 P002.0936;13120 P002.0945;13328 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-27869) 4194304, degreeTerms% "01855 1;01857 -1;05182 -1;07154 -1;06225 -1;08675 -1;08547 -1;11951 -1;09102 -1;12034 -1;09573 -1;09945 -1;12552 -1;12709 -1;12811 -1;13120 -1;12969 -1;13328 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01857 P002.0946;05182 P002.0947;06225 P002.0924;07154 P002.0939;08675 P002.0925;08547 P002.0948;09102 P002.0928;11951 P002.0941;12034 P002.0929;09573 P002.0949;12552 P002.0953;09945 P002.0943;12709 P002.0933;12811 P002.0950;12969 P002.0936;13120 P002.0945;13328 P002.0937"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2810809) 33554432, degreeTerms% "01855 1;01856 -1;05991 -1;07262 -1;12295 -1;12400 -1;09573 -2;09945 -2;12552 -2;12709 -2;12811 -1;13120 -1;12969 -1;13328 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01856 P002.0921;05991 P002.0951;12295 P002.0930;07262 P002.0942;12400 P002.0931;09573 P002.0949;12552 P002.0953;09945 P002.0943;12709 P002.0933;09573 P002.0952;12552 P002.0954;09945 P002.0944;12709 P002.0935;12811 P002.0950;12969 P002.0936;13120 P002.0945;13328 P002.0937"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-347801) 67108864, degreeTerms% "04770 1;04775 -1;16189 -1;16749 -1;16801 -2;18161 -2;21670 -1;21994 -1;16824 -1;21720 -1;18321 -2;22297 -2;22416 -1;24379 -1;24133 -1;24177 -1;24529 -2;24818 -2;25099 -1;25345 -1;24582 -1;25216 -1;24957 -2;25415 -2;25471 -1;25573 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04775 R001.0465;16189 R001.0466;16749 R001.0467;16801 R001.0468;18161 R001.0469;16801 R001.0470;18161 R001.0471;21670 R001.0472;21994 R001.0473;16824 R001.0474;21720 R001.0475;18321 R001.0476;22297 R001.0477;18321 R001.0478;22297 R001.0479;22416 R001.0480;24379 R001.0481;24133 R001.0482;24177 R001.0483;24529 R001.0484;24818 R001.0485;24529 R001.0486;24818 R001.0487;25099 R001.0488;25345 R001.0489;24582 R001.0490;25216 R001.0491;24957 R001.0492;25415 R001.0493;24957 R001.0494;25415 R001.0495;25471 R001.0496;25573 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-331937) 16777216, degreeTerms% "04770 1;04774 -1;16399 -1;16749 -1;18024 -2;18161 -2;21931 -1;21994 -1;21695 -1;21720 -1;22197 -2;22297 -2;24331 -1;24379 -1;22081 -1;24177 -1;24763 -2;24818 -2;25316 -1;25345 -1;25170 -1;25216 -1;25379 -2;25415 -2;25515 -1;25573 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04774 R001.0465;16399 R001.0498;16749 R001.0467;18024 R001.0499;18161 R001.0469;18024 R001.0500;18161 R001.0471;21931 R001.0501;21994 R001.0473;21695 R001.0502;21720 R001.0475;22197 R001.0503;22297 R001.0477;22197 R001.0504;22297 R001.0479;24331 R001.0505;24379 R001.0481;22081 R001.0506;24177 R001.0483;24763 R001.0507;24818 R001.0485;24763 R001.0508;24818 R001.0487;25316 R001.0509;25345 R001.0489;25170 R001.0510;25216 R001.0491;25379 R001.0511;25415 R001.0493;25379 R001.0512;25415 R001.0495;25515 R001.0513;25573 R001.0497"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-7877) 2097152, degreeTerms% "04770 1;04773 -1;16706 -1;16801 -1;18024 -1;18161 -1;21646 -1;21670 -1;21931 -1;21994 -1;18230 -1;18321 -1;22197 -1;22297 -1;22338 -1;22416 -1;24331 -1;24379 -1;24494 -1;24529 -1;24763 -1;24818 -1;25060 -1;25099 -1;25316 -1;25345 -1;24902 -1;24957 -1;25379 -1;25415 -1;25442 -1;25471 -1;25515 -1;25573 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04773 R001.0514;16706 R001.0515;16801 R001.0468;18024 R001.0499;18161 R001.0469;21646 R001.0516;21670 R001.0472;21931 R001.0501;21994 R001.0473;18230 R001.0517;18321 R001.0476;22197 R001.0503;22297 R001.0477;22338 R001.0518;22416 R001.0480;24331 R001.0505;24379 R001.0481;24494 R001.0519;24529 R001.0484;24763 R001.0507;24818 R001.0485;25060 R001.0520;25099 R001.0488;25316 R001.0509;25345 R001.0489;24902 R001.0521;24957 R001.0492;25379 R001.0511;25415 R001.0493;25442 R001.0522;25471 R001.0496;25515 R001.0513;25573 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-7877) 2097152, degreeTerms% "04770 1;04773 -1;16706 -1;16801 -1;18024 -1;18161 -1;21646 -1;21670 -1;21931 -1;21994 -1;18230 -1;18321 -1;22197 -1;22297 -1;22338 -1;22416 -1;24331 -1;24379 -1;24494 -1;24529 -1;24763 -1;24818 -1;25060 -1;25099 -1;25316 -1;25345 -1;24902 -1;24957 -1;25379 -1;25415 -1;25442 -1;25471 -1;25515 -1;25573 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1311727) 33554432, degreeTerms% "04770 1;04772 -1;16731 -1;16824 -1;21695 -1;21720 -1;18230 -2;18321 -2;22197 -2;22297 -2;22338 -1;22416 -1;24331 -1;24379 -1;24553 -1;24582 -1;25170 -1;25216 -1;24902 -2;24957 -2;25379 -2;25415 -2;25442 -1;25471 -1;25515 -1;25573 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04772 R001.0465;16731 R001.0523;16824 R001.0474;21695 R001.0502;21720 R001.0475;18230 R001.0517;18321 R001.0476;22197 R001.0503;22297 R001.0477;18230 R001.0524;18321 R001.0478;22197 R001.0504;22297 R001.0479;22338 R001.0518;22416 R001.0480;24331 R001.0505;24379 R001.0481;24553 R001.0525;24582 R001.0490;25170 R001.0510;25216 R001.0491;24902 R001.0521;24957 R001.0492;25379 R001.0511;25415 R001.0493;24902 R001.0526;24957 R001.0494;25379 R001.0512;25415 R001.0495;25442 R001.0522;25471 R001.0496;25515 R001.0513;25573 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1217667) 33554432, degreeTerms% "04770 1;04771 -1;21753 -1;24133 -1;22081 -1;24177 -1;24494 -2;24529 -2;24763 -2;24818 -2;25060 -1;25099 -1;25316 -1;25345 -1;24553 -1;24582 -1;25170 -1;25216 -1;24902 -2;24957 -2;25379 -2;25415 -2;25442 -1;25471 -1;25515 -1;25573 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04771 R001.0465;21753 R001.0527;24133 R001.0482;22081 R001.0506;24177 R001.0483;24494 R001.0519;24529 R001.0484;24763 R001.0507;24818 R001.0485;24494 R001.0528;24529 R001.0486;24763 R001.0508;24818 R001.0487;25060 R001.0520;25099 R001.0488;25316 R001.0509;25345 R001.0489;24553 R001.0525;24582 R001.0490;25170 R001.0510;25216 R001.0491;24902 R001.0521;24957 R001.0492;25379 R001.0511;25415 R001.0493;24902 R001.0526;24957 R001.0494;25379 R001.0512;25415 R001.0495;25442 R001.0522;25471 R001.0496;25515 R001.0513;25573 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00436 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1390747) 33554432, degreeTerms% "00436 1;00443 -1;00982 -1;02491 -1;01652 -2;02996 -2;02384 -1;03504 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00443 P001.0481;00982 P001.0523;01652 P001.0524;01652 P001.0525;02384 P001.0526;02491 P001.0577;02996 P001.0528;02996 P001.0570;03504 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00436 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-114195) 16777216, degreeTerms% "00436 1;00437 -1;01899 -1;02491 -1;02692 -2;02996 -2;03258 -1;03504 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00437 P001.0481;01899 P001.0537;02491 P001.0577;02692 P001.0573;02996 P001.0528;02692 P001.0536;02996 P001.0570;03258 P001.0534;03504 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00436 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (533707) 16777216, degreeTerms% "00436 1;00439 -1;01229 -1;01652 -1;02692 -1;02996 -1;02177 -1;02384 -1;03258 -1;03504 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00439 P001.0571;01229 P001.0531;01652 P001.0524;02177 P001.0532;02384 P001.0526;02692 P001.0573;02996 P001.0528;03258 P001.0534;03504 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (533707) 16777216, degreeTerms% "00436 1;00439 -1;01229 -1;01652 -1;02692 -1;02996 -1;02177 -1;02384 -1;03258 -1;03504 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1999563) 33554432, degreeTerms% "01892 1;01895 -1;04781 -1;06104 -1;07148 -2;08710 -2;11963 -1;12060 -1;07274 -1;12388 -1;09931 -2;12695 -2;13126 -1;13341 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01895 P002.0921;04781 P002.0938;06104 P002.0923;07148 P002.0939;08710 P002.0925;07148 P002.0940;08710 P002.0927;11963 P002.0941;12060 P002.0929;07274 P002.0942;12388 P002.0931;09931 P002.0943;12695 P002.0933;09931 P002.0944;12695 P002.0935;13126 P002.0945;13341 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-861651) 33554432, degreeTerms% "01892 1;01899 -1;04512 -1;06104 -1;06239 -2;08710 -2;09108 -1;12060 -1;12326 -1;12388 -1;12565 -2;12695 -2;12982 -1;13341 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01899 P002.0921;04512 P002.0922;06104 P002.0923;06239 P002.0924;08710 P002.0925;06239 P002.0926;08710 P002.0927;09108 P002.0928;12060 P002.0929;12326 P002.0955;12388 P002.0931;12565 P002.0932;12695 P002.0933;12565 P002.0934;12695 P002.0935;12982 P002.0936;13341 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32447) 2097152, degreeTerms% "01892 1;01894 -1;05126 -1;07148 -1;06239 -1;08710 -1;08553 -1;11963 -1;09108 -1;12060 -1;09559 -1;09931 -1;12565 -1;12695 -1;12817 -1;13126 -1;12982 -1;13341 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01894 P002.0946;05126 P002.0947;06239 P002.0924;07148 P002.0939;08710 P002.0925;08553 P002.0948;09108 P002.0928;11963 P002.0941;12060 P002.0929;09559 P002.0949;12565 P002.0932;09931 P002.0943;12695 P002.0933;12817 P002.0950;12982 P002.0936;13126 P002.0945;13341 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-32447) 2097152, degreeTerms% "01892 1;01894 -1;05126 -1;07148 -1;06239 -1;08710 -1;08553 -1;11963 -1;09108 -1;12060 -1;09559 -1;09931 -1;12565 -1;12695 -1;12817 -1;13126 -1;12982 -1;13341 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04080
end
