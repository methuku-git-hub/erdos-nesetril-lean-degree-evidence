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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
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
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024

@[expose] public section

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
