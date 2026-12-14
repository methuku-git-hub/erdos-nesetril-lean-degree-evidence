module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R002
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.Keys.P009
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-45909) 33554432, degreeTerms% "05129 1;05132 -1;17928 -1;18124 -1;18447 -1;18863 -1;21833 -1;21969 -1;22534 -1;22591 -1;25623 -1;25681 -1;25843 -1;25890 -1;25998 -1;26042 -1;26735 -1;26801 -1;25965 -1;26508 -1;26079 -1;26618 -1;28088 -1;28122 -1;28178 -1;28244 -1;28466 -1;28521 -1;28576 -1;28642 -1;28697 -1;28763 -1;28829 -1;28907 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05132 R002.0854;17928 R002.0911;18124 R002.0859;18447 R002.0889;18863 R002.0860;21833 R002.0904;21969 R002.0861;22534 R002.0890;22591 R002.0862;25623 R002.0927;25681 R002.0867;25843 R002.0920;25890 R002.0868;25998 R002.0906;26042 R002.0869;26735 R002.0894;26801 R002.0870;25965 R002.0913;26508 R002.0875;26079 R002.0897;26618 R002.0876;28088 R002.0908;28122 R002.0877;28178 R002.0898;28244 R002.0878;28466 R002.0914;28521 R002.0883;28576 R002.0901;28642 R002.0884;28697 R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (264605) 8388608, degreeTerms% "05129 1;05131 -1;18000 -1;18235 -1;22061 -1;22203 -1;18948 -1;19076 -1;22690 -1;22780 -1;25623 -1;25681 -1;25843 -1;25890 -1;25998 -1;26042 -1;26735 -1;26801 -1;27414 -1;27434 -1;28271 -1;28302 -1;27502 -1;27743 -1;28355 -1;28421 -1;28466 -1;28521 -1;28576 -1;28642 -1;28697 -1;28763 -1;28829 -1;28907 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05131 R002.0854;18000 R002.0915;18235 R002.0863;22061 R002.0891;22203 R002.0864;18948 R002.0905;19076 R002.0865;22690 R002.0892;22780 R002.0866;25623 R002.0927;25681 R002.0867;25843 R002.0920;25890 R002.0868;25998 R002.0906;26042 R002.0869;26735 R002.0894;26801 R002.0870;27414 R002.0916;27434 R002.0925;28271 R002.0899;28302 R002.0880;27502 R002.0909;27743 R002.0926;28355 R002.0900;28421 R002.0882;28466 R002.0914;28521 R002.0883;28576 R002.0901;28642 R002.0884;28697 R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (265637) 8388608, degreeTerms% "05129 1;05130 -1;21795 -1;24156 -1;22164 -1;24223 -1;24512 -1;24739 -1;25758 -1;26440 -1;25965 -1;26508 -1;26079 -1;26618 -1;28088 -1;28122 -1;28178 -1;28244 -1;27414 -1;27434 -1;28271 -1;28302 -1;27502 -1;27743 -1;28355 -1;28421 -1;28466 -1;28521 -1;28576 -1;28642 -1;28697 -1;28763 -1;28829 -1;28907 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05130 R002.0854;21795 R002.0917;24156 R002.0871;22164 R002.0895;24223 R002.0923;24512 R002.0907;24739 R002.0873;25758 R002.0896;26440 R002.0924;25965 R002.0913;26508 R002.0875;26079 R002.0897;26618 R002.0876;28088 R002.0908;28122 R002.0877;28178 R002.0898;28244 R002.0878;27414 R002.0916;27434 R002.0925;28271 R002.0899;28302 R002.0880;27502 R002.0909;27743 R002.0926;28355 R002.0900;28421 R002.0882;28466 R002.0914;28521 R002.0883;28576 R002.0901;28642 R002.0884;28697 R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-153277) 33554432, degreeTerms% "00096 1;00097 -1;00386 -1;00654 -1;00553 -1;00703 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00097 P001.0569;00386 P001.0477;00553 P001.0478;00654 P001.0479;00703 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-153277) 33554432, degreeTerms% "00096 1;00097 -1;00386 -1;00654 -1;00553 -1;00703 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-588451) 2097152, degreeTerms% "00096 1;00104 -1;00314 -1;00553 -2;00703 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00104 P001.0443;00314 P001.0481;00553 P001.0478;00553 P001.0482;00703 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2085823) 67108864, degreeTerms% "00368 1;00371 -1;01212 -1;02747 -1;01589 -1;03007 -1;02093 -1;03201 -1;02331 -1;03447 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00371 P001.0481;01212 P001.0535;01589 P001.0525;02093 P001.0532;02331 P001.0526;02747 P001.0536;03007 P001.0529;03201 P001.0534;03447 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-881069) 33554432, degreeTerms% "00368 1;00369 -1;02008 -1;02747 -1;02465 -1;03007 -1;02593 -1;03201 -1;02886 -1;03447 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00369 P001.0481;02008 P001.0537;02465 P003.0965;02593 P001.0533;02886 P001.0528;02747 P001.0536;03007 P001.0529;03201 P001.0534;03447 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-457279) 16777216, degreeTerms% "00368 1;00387 -1;00930 -1;01589 -1;02465 -1;03007 -1;01506 -1;02331 -1;02886 -1;03447 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00387 P001.0481;00930 P001.0566;01506 P001.0524;01589 P001.0525;02331 P001.0526;02465 P003.0965;02886 P001.0528;03007 P001.0529;03447 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-109577) 67108864, degreeTerms% "00368 1;00377 -1;01128 -1;02093 -1;02593 -1;03201 -1;01506 -1;02331 -1;02886 -1;03447 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00377 P001.0481;01128 P001.0531;01506 P001.0524;02093 P001.0532;02331 P001.0526;02593 P001.0533;02886 P001.0528;03201 P001.0534;03447 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1131123) 67108864, degreeTerms% "01994 1;01996 -1;05142 -1;06380 -1;07173 -1;08884 -1;08606 -1;09151 -1;11997 -1;12127 -1;09585 -1;12577 -1;09965 -1;12722 -1;12791 -1;13019 -1;13100 -1;13378 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01996 P002.0921;05142 P002.0956;06380 P002.0926;07173 P002.0940;08884 P002.0927;08606 P002.0948;09151 P002.0928;11997 P002.0941;12127 P002.0929;09585 P002.0952;12577 P002.0934;09965 P002.0944;12722 P002.0935;12791 P002.0950;13019 P002.0936;13100 P002.0945;13378 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-291847) 16777216, degreeTerms% "01994 1;02008 -1;04551 -1;06380 -1;06185 -1;08884 -1;06343 -1;09151 -1;08833 -1;12127 -1;12304 -1;12577 -1;12354 -1;12722 -1;12529 -1;13019 -1;12622 -1;13378 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02008 P002.0921;04551 P002.0922;06185 P002.0923;06343 P002.0924;08833 P002.0925;06380 P002.0926;08884 P002.0927;09151 P002.0928;12127 P002.0929;12304 P002.0955;12354 P002.0931;12529 P003.0963;12622 P002.0933;12577 P002.0934;12722 P002.0935;13019 P002.0936;13378 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (176581) 33554432, degreeTerms% "01994 1;02003 -1;04812 -1;07173 -1;06185 -1;08884 -1;07118 -1;11997 -1;08833 -1;12127 -1;07242 -1;09965 -1;12354 -1;12722 -1;09835 -1;13100 -1;12622 -1;13378 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02003 P002.0921;04812 P002.0938;06185 P002.0923;07118 P002.0939;08833 P002.0925;07173 P002.0940;08884 P002.0927;11997 P002.0941;12127 P002.0929;07242 P002.0942;12354 P002.0931;09835 P002.0943;12622 P002.0933;09965 P002.0944;12722 P002.0935;13100 P002.0945;13378 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-14361) 16777216, degreeTerms% "01994 1;01999 -1;05076 -1;08606 -1;06343 -1;09151 -1;07118 -1;11997 -1;08833 -1;12127 -1;09521 -1;12791 -1;12529 -1;13019 -1;09835 -1;13100 -1;12622 -1;13378 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01999 P002.0921;05076 P002.0947;06343 P002.0924;07118 P002.0939;08833 P002.0925;08606 P002.0948;09151 P002.0928;11997 P002.0941;12127 P002.0929;09521 P003.0960;12529 P003.0963;09835 P002.0943;12622 P002.0933;12791 P002.0950;13019 P002.0936;13100 P002.0945;13378 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (19147) 8388608, degreeTerms% "01994 1;01995 -1;06047 -1;09585 -1;12304 -1;12577 -1;07242 -1;09965 -1;12354 -1;12722 -1;09521 -1;12791 -1;12529 -1;13019 -1;09835 -1;13100 -1;12622 -1;13378 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01995 P002.0921;06047 P002.0951;12304 P002.0955;07242 P002.0942;12354 P002.0931;09521 P003.0960;12529 P003.0963;09835 P002.0943;12622 P002.0933;09585 P002.0952;12577 P002.0934;09965 P002.0944;12722 P002.0935;12791 P002.0950;13019 P002.0936;13100 P002.0945;13378 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-68123) 67108864, degreeTerms% "00367 1;00386 -1;00929 -1;01588 -1;01505 -1;02330 -1;02462 -1;03006 -1;02883 -1;03446 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00386 P001.0481;00929 P001.0523;01505 P001.0524;01588 P001.0525;02330 P001.0526;02462 P001.0527;02883 P001.0528;03006 P001.0529;03446 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-730105) 16777216, degreeTerms% "00367 1;00370 -1;01211 -1;01588 -1;02092 -1;02330 -1;02745 -1;03006 -1;03200 -1;03446 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00370 P001.0481;01211 P001.0535;01588 P001.0525;02092 P001.0532;02330 P001.0526;02745 P001.0536;03006 P001.0529;03200 P001.0534;03446 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (38159) 524288, degreeTerms% "00367 1;00376 -1;01126 -1;01505 -1;02092 -1;02330 -1;02587 -1;02883 -1;03200 -1;03446 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00376 P001.0481;01126 P001.0531;01505 P001.0524;02092 P001.0532;02330 P001.0526;02587 P001.0533;02883 P001.0528;03200 P001.0534;03446 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2288943) 67108864, degreeTerms% "00367 1;00368 -1;01994 -1;02462 -1;02745 -1;03006 -1;02587 -1;02883 -1;03200 -1;03446 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00368 P001.0481;01994 P001.0537;02462 P001.0527;02587 P001.0533;02883 P001.0528;02745 P001.0536;03006 P001.0529;03200 P001.0534;03446 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-574679) 33554432, degreeTerms% "01205 1;01212 -1;04013 -1;05606 -1;04293 -1;06539 -1;05285 -1;08406 -1;05926 -1;08990 -1;06126 -1;09702 -1;06537 -1;10272 -1;08734 -1;10672 -1;08989 -1;10906 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01212 P002.0680;04013 P002.0681;04293 P002.0653;05285 P002.0669;05926 P002.0655;06126 P002.0677;06537 P002.0657;08734 P002.0671;08989 P002.0659;05606 P002.0682;06539 P002.0661;08406 P002.0673;08990 P002.0663;09702 P002.0692;10272 P002.0687;10672 P002.0675;10906 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (7063) 67108864, degreeTerms% "01205 1;01206 -1;05141 -1;05606 -1;06128 -1;06539 -1;08250 -1;08406 -1;08735 -1;08990 -1;09583 -1;09702 -1;09700 -1;10272 -1;10388 -1;10672 -1;10671 -1;10906 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01206 P002.0680;05141 P002.0683;06128 R002.0853;05606 P002.0682;06539 P002.0661;08250 P002.0691;08735 P002.0662;08406 P002.0673;08990 P002.0663;09583 P002.0678;09700 P002.0686;09702 P002.0692;10272 P002.0687;10388 P002.0674;10671 P002.0666;10672 P002.0675;10906 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-245247) 67108864, degreeTerms% "01205 1;01213 -1;04012 -1;04293 -1;06128 -1;06539 -1;05284 -1;05926 -1;08735 -1;08990 -1;05603 -1;06537 -1;09700 -1;10272 -1;08405 -1;08989 -1;10671 -1;10906 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01213 P002.0651;04012 P005.1672;04293 P002.0653;05284 P002.0654;05926 P002.0655;05603 P002.0656;06537 P002.0657;08405 P002.0658;08989 P002.0659;06128 R002.0853;06539 P002.0661;08735 P002.0662;08990 P002.0663;09700 P002.0686;10272 P002.0687;10671 P002.0666;10906 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1051609) 67108864, degreeTerms% "01205 1;01209 -1;04911 -1;05285 -1;08250 -1;08406 -1;05284 -1;05926 -1;08735 -1;08990 -1;08247 -1;08734 -1;10388 -1;10672 -1;08405 -1;08989 -1;10671 -1;10906 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01209 P002.0680;04911 P002.0690;05284 P002.0654;05285 P002.0669;05926 P002.0655;08247 P002.0689;08405 P002.0658;08734 P002.0671;08989 P002.0659;08250 P002.0691;08735 P002.0662;08406 P002.0673;08990 P002.0663;10388 P002.0674;10671 P002.0666;10672 P002.0675;10906 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-16299) 67108864, degreeTerms% "01205 1;01207 -1;05137 -1;06126 -1;09583 -1;09702 -1;05603 -1;06537 -1;09700 -1;10272 -1;08247 -1;08734 -1;10388 -1;10672 -1;08405 -1;08989 -1;10671 -1;10906 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01207 P002.0651;05137 P002.0676;05603 P002.0656;06126 P002.0677;06537 P002.0657;08247 P002.0689;08405 P002.0658;08734 P002.0671;08989 P002.0659;09583 P002.0678;09700 P002.0686;09702 P002.0692;10272 P002.0687;10388 P002.0674;10671 P002.0666;10672 P002.0675;10906 P002.0667"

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
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-497333) 67108864, degreeTerms% "05136 1;05142 -1;16292 -1;16947 -1;17042 -1;18535 -1;18125 -1;18864 -1;21970 -1;22593 -1;18234 -1;22201 -1;19074 -1;22777 -1;25679 -1;25891 -1;26041 -1;26802 -1;24170 -1;24234 -1;24738 -1;26454 -1;26526 -1;26636 -1;28123 -1;28245 -1;27433 -1;28301 -1;27742 -1;28422 -1;28522 -1;28643 -1;28764 -1;28908 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05142 R002.0854;16292 R002.0855;16947 R002.0856;17042 R002.0857;18535 R002.0858;18125 R002.0859;18864 R002.0860;21970 R002.0861;22593 R002.0862;18234 R002.0863;22201 R002.0864;19074 R002.0865;22777 R002.0866;25679 R002.0867;25891 R002.0868;26041 R002.0869;26802 R002.0870;24170 R002.0871;24234 R002.0923;24738 R002.0873;26454 R002.0924;26526 R002.0875;26636 R002.0876;28123 R002.0877;28245 R002.0878;27433 R002.0925;28301 R002.0880;27742 R002.0926;28422 R002.0882;28522 R002.0883;28643 R002.0884;28764 R002.0885;28908 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-281739) 33554432, degreeTerms% "05136 1;05141 -1;16433 -1;16947 -1;18399 -1;18535 -1;18455 -1;18864 -1;22536 -1;22593 -1;22060 -1;22201 -1;22688 -1;22777 -1;25846 -1;25891 -1;26736 -1;26802 -1;22179 -1;24234 -1;25775 -1;26454 -1;26089 -1;26636 -1;28179 -1;28245 -1;28270 -1;28301 -1;28356 -1;28422 -1;28577 -1;28643 -1;28830 -1;28908 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05141 R002.0854;16433 R002.0887;16947 R002.0856;18399 R002.0888;18535 R002.0858;18455 R002.0889;18864 R002.0860;22536 R002.0890;22593 R002.0862;22060 R002.0891;22201 R002.0864;22688 R002.0892;22777 R002.0866;25846 R002.0920;25891 R002.0868;26736 R002.0894;26802 R002.0870;22179 R002.0895;24234 R002.0923;25775 R002.0896;26454 R002.0924;26089 R002.0897;26636 R002.0876;28179 R002.0898;28245 R002.0878;28270 R002.0899;28301 R002.0880;28356 R002.0900;28422 R002.0882;28577 R002.0901;28643 R002.0884;28830 R002.0902;28908 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-159711) 33554432, degreeTerms% "05136 1;05140 -1;16709 -1;17042 -1;18399 -1;18535 -1;21834 -1;21970 -1;22536 -1;22593 -1;18947 -1;19074 -1;22688 -1;22777 -1;25995 -1;26041 -1;26736 -1;26802 -1;24503 -1;24738 -1;25775 -1;26454 -1;28089 -1;28123 -1;28179 -1;28245 -1;27491 -1;27742 -1;28356 -1;28422 -1;28698 -1;28764 -1;28830 -1;28908 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05140 R002.0854;16709 R002.0903;17042 R002.0857;18399 R002.0888;18535 R002.0858;21834 R002.0904;21970 R002.0861;22536 R002.0890;22593 R002.0862;18947 R002.0905;19074 R002.0865;22688 R002.0892;22777 R002.0866;25995 R002.0906;26041 R002.0869;26736 R002.0894;26802 R002.0870;24503 R002.0907;24738 R002.0873;25775 R002.0896;26454 R002.0924;28089 R002.0908;28123 R002.0877;28179 R002.0898;28245 R002.0878;27491 R002.0909;27742 R002.0926;28356 R002.0900;28422 R002.0882;28698 R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1219741) 67108864, degreeTerms% "05136 1;05139 -1;17925 -1;18125 -1;18455 -1;18864 -1;21834 -1;21970 -1;22536 -1;22593 -1;25625 -1;25679 -1;25846 -1;25891 -1;25995 -1;26041 -1;26736 -1;26802 -1;25971 -1;26526 -1;26089 -1;26636 -1;28089 -1;28123 -1;28179 -1;28245 -1;28467 -1;28522 -1;28577 -1;28643 -1;28698 -1;28764 -1;28830 -1;28908 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05139 R002.0854;17925 R002.0930;18125 R002.0859;18455 R002.0889;18864 R002.0860;21834 R002.0904;21970 R002.0861;22536 R002.0890;22593 R002.0862;25625 R002.0927;25679 R002.0867;25846 R002.0920;25891 R002.0868;25995 R002.0906;26041 R002.0869;26736 R002.0894;26802 R002.0870;25971 R002.0931;26526 R002.0875;26089 R002.0897;26636 R002.0876;28089 R002.0908;28123 R002.0877;28179 R002.0898;28245 R002.0878;28467 R002.0914;28522 R002.0883;28577 R002.0901;28643 R002.0884;28698 R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (368827) 33554432, degreeTerms% "05136 1;05138 -1;18003 -1;18234 -1;22060 -1;22201 -1;18947 -1;19074 -1;22688 -1;22777 -1;25625 -1;25679 -1;25846 -1;25891 -1;25995 -1;26041 -1;26736 -1;26802 -1;27411 -1;27433 -1;28270 -1;28301 -1;27491 -1;27742 -1;28356 -1;28422 -1;28467 -1;28522 -1;28577 -1;28643 -1;28698 -1;28764 -1;28830 -1;28908 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05138 R002.0854;18003 R002.0915;18234 R002.0863;22060 R002.0891;22201 R002.0864;18947 R002.0905;19074 R002.0865;22688 R002.0892;22777 R002.0866;25625 R002.0927;25679 R002.0867;25846 R002.0920;25891 R002.0868;25995 R002.0906;26041 R002.0869;26736 R002.0894;26802 R002.0870;27411 R002.0916;27433 R002.0925;28270 R002.0899;28301 R002.0880;27491 R002.0909;27742 R002.0926;28356 R002.0900;28422 R002.0882;28467 R002.0914;28522 R002.0883;28577 R002.0901;28643 R002.0884;28698 R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (154799) 16777216, degreeTerms% "05136 1;05137 -1;21800 -1;24170 -1;22179 -1;24234 -1;24503 -1;24738 -1;25775 -1;26454 -1;25971 -1;26526 -1;26089 -1;26636 -1;28089 -1;28123 -1;28179 -1;28245 -1;27411 -1;27433 -1;28270 -1;28301 -1;27491 -1;27742 -1;28356 -1;28422 -1;28467 -1;28522 -1;28577 -1;28643 -1;28698 -1;28764 -1;28830 -1;28908 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05137 R002.0854;21800 R002.0917;24170 R002.0871;22179 R002.0895;24234 R002.0923;24503 R002.0907;24738 R002.0873;25775 R002.0896;26454 R002.0924;25971 R002.0931;26526 R002.0875;26089 R002.0897;26636 R002.0876;28089 R002.0908;28123 R002.0877;28179 R002.0898;28245 R002.0878;27411 R002.0916;27433 R002.0925;28270 R002.0899;28301 R002.0880;27491 R002.0909;27742 R002.0926;28356 R002.0900;28422 R002.0882;28467 R002.0914;28522 R002.0883;28577 R002.0901;28643 R002.0884;28698 R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-953471) 33554432, degreeTerms% "00402 1;00414 -1;00947 -1;01627 -1;01623 -1;02364 -1;02423 -1;02934 -1;02925 -1;03467 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00414 P001.0481;00947 P001.0523;01623 P002.0684;01627 P001.0525;02364 P002.0685;02423 P001.0577;02925 P001.0528;02934 P001.0570;03467 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3632357) 67108864, degreeTerms% "00402 1;00405 -1;01248 -1;01627 -1;02155 -1;02364 -1;02630 -1;02934 -1;03221 -1;03467 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00405 P001.0481;01248 P001.0535;01627 P001.0525;02155 P001.0532;02364 P002.0685;02630 P001.0536;02934 P001.0570;03221 P001.0534;03467 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (603045) 33554432, degreeTerms% "00402 1;00408 -1;01244 -1;01623 -1;02155 -1;02364 -1;02621 -1;02925 -1;03221 -1;03467 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00408 P001.0481;01244 P001.0572;01623 P002.0684;02155 P001.0532;02364 P002.0685;02621 P001.0573;02925 P001.0528;03221 P001.0534;03467 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-298299) 33554432, degreeTerms% "00402 1;00403 -1;01835 -1;02423 -1;02630 -1;02934 -1;02621 -1;02925 -1;03221 -1;03467 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00403 P001.0481;01835 P001.0537;02423 P001.0577;02621 P001.0573;02925 P001.0528;02630 P001.0536;02934 P001.0570;03221 P001.0534;03467 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-491367) 16777216, degreeTerms% "01241 1;01255 -1;04026 -1;05620 -1;04310 -1;06553 -1;05341 -1;08420 -1;05950 -1;09004 -1;06163 -1;09669 -1;06614 -1;10250 -1;08867 -1;10686 -1;09076 -1;10919 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01255 P002.0680;04026 P002.0652;04310 P002.0653;05341 P002.0654;05950 P002.0655;05620 P002.0656;06553 P002.0657;08420 P002.0658;09004 P002.0659;06163 P002.0660;06614 P002.0661;08867 P002.0662;09076 P002.0663;09669 P002.0664;10250 P002.0665;10686 P002.0666;10919 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5029539) 67108864, degreeTerms% "01241 1;01243 -1;05148 -1;05620 -1;06140 -1;06553 -1;08276 -1;08420 -1;08763 -1;09004 -1;09537 -1;09669 -1;09708 -1;10250 -1;10401 -1;10686 -1;10720 -1;10919 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01243 P002.0680;05148 P002.0676;05620 P002.0656;06140 R002.0918;06553 P002.0657;08276 P002.0670;08420 P002.0658;08763 P002.0671;09004 P002.0659;09537 P002.0678;09669 P002.0664;09708 P002.0679;10250 P002.0665;10401 P002.0674;10686 P002.0666;10720 P002.0675;10919 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (18801) 33554432, degreeTerms% "01241 1;01250 -1;04063 -1;04310 -1;06140 -1;06553 -1;05389 -1;05950 -1;08763 -1;09004 -1;05645 -1;06614 -1;09708 -1;10250 -1;08466 -1;09076 -1;10720 -1;10919 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01250 P002.0680;04063 R002.0919;04310 P002.0653;05389 P002.0669;05950 P002.0655;06140 R002.0918;06553 P002.0657;08763 P002.0671;09004 P002.0659;05645 P002.0682;06614 P002.0661;08466 P002.0673;09076 P002.0663;09708 P002.0679;10250 P002.0665;10720 P002.0675;10919 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1996713) 67108864, degreeTerms% "01241 1;01246 -1;04928 -1;05341 -1;08276 -1;08420 -1;05389 -1;05950 -1;08763 -1;09004 -1;08314 -1;08867 -1;10401 -1;10686 -1;08466 -1;09076 -1;10720 -1;10919 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01246 P002.0680;04928 P002.0668;05341 P002.0654;05389 P002.0669;05950 P002.0655;08276 P002.0670;08420 P002.0658;08763 P002.0671;09004 P002.0659;08314 P002.0672;08867 P002.0662;08466 P002.0673;09076 P002.0663;10401 P002.0674;10686 P002.0666;10720 P002.0675;10919 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1687565) 67108864, degreeTerms% "01241 1;01242 -1;05172 -1;06163 -1;09537 -1;09669 -1;05645 -1;06614 -1;09708 -1;10250 -1;08314 -1;08867 -1;10401 -1;10686 -1;08466 -1;09076 -1;10720 -1;10919 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01242 P002.0680;05172 P002.0683;06163 P002.0660;05645 P002.0682;06614 P002.0661;08314 P002.0672;08867 P002.0662;08466 P002.0673;09076 P002.0663;09537 P002.0678;09669 P002.0664;09708 P002.0679;10250 P002.0665;10401 P002.0674;10686 P002.0666;10720 P002.0675;10919 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-585115) 33554432, degreeTerms% "05143 1;05149 -1;16293 -1;16954 -1;17045 -1;18536 -1;18140 -1;18873 -1;21973 -1;22594 -1;18237 -1;22205 -1;19077 -1;22781 -1;25682 -1;25892 -1;26043 -1;26803 -1;24164 -1;24231 -1;24728 -1;26450 -1;26532 -1;26642 -1;28124 -1;28246 -1;27428 -1;28303 -1;27736 -1;28423 -1;28523 -1;28644 -1;28765 -1;28909 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05149 R002.0854;16293 R002.0855;16954 R002.0856;17045 R002.0857;18536 R002.0858;18140 R002.0859;18873 R002.0860;21973 R002.0861;22594 R002.0862;18237 R002.0863;22205 R002.0864;19077 R002.0865;22781 R002.0866;25682 R002.0867;25892 R002.0868;26043 R002.0869;26803 R002.0870;24164 R002.0871;24231 R002.0872;24728 R002.0873;26450 R002.0874;26532 R002.0875;26642 R002.0876;28124 R002.0877;28246 R002.0878;27428 R002.0879;28303 R002.0880;27736 R002.0881;28423 R002.0882;28523 R002.0883;28644 R002.0884;28765 R002.0885;28909 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4148891) 67108864, degreeTerms% "05143 1;05148 -1;16434 -1;16954 -1;18400 -1;18536 -1;18461 -1;18873 -1;22538 -1;22594 -1;22063 -1;22205 -1;22691 -1;22781 -1;25847 -1;25892 -1;26737 -1;26803 -1;22166 -1;24231 -1;25768 -1;26450 -1;26091 -1;26642 -1;28180 -1;28246 -1;28272 -1;28303 -1;28357 -1;28423 -1;28578 -1;28644 -1;28831 -1;28909 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05148 R002.0854;16434 R002.0887;16954 R002.0856;18400 R002.0888;18536 R002.0858;18461 R002.0889;18873 R002.0860;22538 R002.0890;22594 R002.0862;22063 R002.0891;22205 R002.0864;22691 R002.0892;22781 R002.0866;25847 R002.0920;25892 R002.0868;26737 R002.0894;26803 R002.0870;22166 R002.0895;24231 R002.0872;25768 R002.0896;26450 R002.0874;26091 R002.0897;26642 R002.0876;28180 R002.0898;28246 R002.0878;28272 R002.0899;28303 R002.0880;28357 R002.0900;28423 R002.0882;28578 R002.0901;28644 R002.0884;28831 R002.0902;28909 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-362785) 16777216, degreeTerms% "05143 1;05147 -1;16719 -1;17045 -1;18400 -1;18536 -1;21837 -1;21973 -1;22538 -1;22594 -1;18949 -1;19077 -1;22691 -1;22781 -1;25999 -1;26043 -1;26737 -1;26803 -1;24506 -1;24728 -1;25768 -1;26450 -1;28090 -1;28124 -1;28180 -1;28246 -1;27495 -1;27736 -1;28357 -1;28423 -1;28699 -1;28765 -1;28831 -1;28909 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05147 R002.0854;16719 R002.0903;17045 R002.0857;18400 R002.0888;18536 R002.0858;21837 R002.0904;21973 R002.0861;22538 R002.0890;22594 R002.0862;18949 R002.0905;19077 R002.0865;22691 R002.0892;22781 R002.0866;25999 R002.0906;26043 R002.0869;26737 R002.0894;26803 R002.0870;24506 R002.0907;24728 R002.0873;25768 R002.0896;26450 R002.0874;28090 R002.0908;28124 R002.0877;28180 R002.0898;28246 R002.0878;27495 R002.0909;27736 R002.0881;28357 R002.0900;28423 R002.0882;28699 R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (250361) 8388608, degreeTerms% "05143 1;05146 -1;17935 -1;18140 -1;18461 -1;18873 -1;21837 -1;21973 -1;22538 -1;22594 -1;25628 -1;25682 -1;25847 -1;25892 -1;25999 -1;26043 -1;26737 -1;26803 -1;25973 -1;26532 -1;26091 -1;26642 -1;28090 -1;28124 -1;28180 -1;28246 -1;28468 -1;28523 -1;28578 -1;28644 -1;28699 -1;28765 -1;28831 -1;28909 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05146 R002.0854;17935 R002.0911;18140 R002.0859;18461 R002.0889;18873 R002.0860;21837 R002.0904;21973 R002.0861;22538 R002.0890;22594 R002.0862;25628 R002.0912;25682 R002.0867;25847 R002.0920;25892 R002.0868;25999 R002.0906;26043 R002.0869;26737 R002.0894;26803 R002.0870;25973 R002.0913;26532 R002.0875;26091 R002.0897;26642 R002.0876;28090 R002.0908;28124 R002.0877;28180 R002.0898;28246 R002.0878;28468 R002.0914;28523 R002.0883;28578 R002.0901;28644 R002.0884;28699 R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1159943) 33554432, degreeTerms% "05143 1;05145 -1;18004 -1;18237 -1;22063 -1;22205 -1;18949 -1;19077 -1;22691 -1;22781 -1;25628 -1;25682 -1;25847 -1;25892 -1;25999 -1;26043 -1;26737 -1;26803 -1;27403 -1;27428 -1;28272 -1;28303 -1;27495 -1;27736 -1;28357 -1;28423 -1;28468 -1;28523 -1;28578 -1;28644 -1;28699 -1;28765 -1;28831 -1;28909 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05145 R002.0854;18004 R002.0915;18237 R002.0863;22063 R002.0891;22205 R002.0864;18949 R002.0905;19077 R002.0865;22691 R002.0892;22781 R002.0866;25628 R002.0912;25682 R002.0867;25847 R002.0920;25892 R002.0868;25999 R002.0906;26043 R002.0869;26737 R002.0894;26803 R002.0870;27403 R002.0916;27428 R002.0879;28272 R002.0899;28303 R002.0880;27495 R002.0909;27736 R002.0881;28357 R002.0900;28423 R002.0882;28468 R002.0914;28523 R002.0883;28578 R002.0901;28644 R002.0884;28699 R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-784523) 67108864, degreeTerms% "05143 1;05144 -1;21785 -1;24164 -1;22166 -1;24231 -1;24506 -1;24728 -1;25768 -1;26450 -1;25973 -1;26532 -1;26091 -1;26642 -1;28090 -1;28124 -1;28180 -1;28246 -1;27403 -1;27428 -1;28272 -1;28303 -1;27495 -1;27736 -1;28357 -1;28423 -1;28468 -1;28523 -1;28578 -1;28644 -1;28699 -1;28765 -1;28831 -1;28909 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05144 R002.0854;21785 R002.0921;24164 R002.0871;22166 R002.0895;24231 R002.0872;24506 R002.0907;24728 R002.0873;25768 R002.0896;26450 R002.0874;25973 R002.0913;26532 R002.0875;26091 R002.0897;26642 R002.0876;28090 R002.0908;28124 R002.0877;28180 R002.0898;28246 R002.0878;27403 R002.0916;27428 R002.0879;28272 R002.0899;28303 R002.0880;27495 R002.0909;27736 R002.0881;28357 R002.0900;28423 R002.0882;28468 R002.0914;28523 R002.0883;28578 R002.0901;28644 R002.0884;28699 R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5642005) 67108864, degreeTerms% "01260 1;01267 -1;04046 -1;05627 -1;04315 -1;06567 -1;05355 -1;08433 -1;05955 -1;09023 -1;06144 -1;09681 -1;06565 -1;10261 -1;08783 -1;10700 -1;09022 -1;10925 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01267 P002.0680;04046 P002.0681;04315 P002.0653;05355 P002.0669;05955 P002.0655;06144 P002.0677;06565 P002.0657;08783 P002.0671;09022 P002.0659;05627 P002.0682;06567 P002.0661;08433 P002.0673;09023 P002.0663;09681 P002.0679;10261 P002.0665;10700 P002.0675;10925 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7561073) 67108864, degreeTerms% "01260 1;01261 -1;05155 -1;05627 -1;06147 -1;06567 -1;08286 -1;08433 -1;08784 -1;09023 -1;09550 -1;09681 -1;09680 -1;10261 -1;10407 -1;10700 -1;10699 -1;10925 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01261 P002.0680;05155 P002.0683;06147 P002.0660;05627 P002.0682;06567 P002.0661;08286 P002.0672;08784 P002.0662;08433 P002.0673;09023 P002.0663;09550 P002.0678;09680 P002.0664;09681 P002.0679;10261 P002.0665;10407 P002.0674;10699 P002.0666;10700 P002.0675;10925 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-763965) 16777216, degreeTerms% "01260 1;01268 -1;04045 -1;04315 -1;06147 -1;06567 -1;05354 -1;05955 -1;08784 -1;09023 -1;05624 -1;06565 -1;09680 -1;10261 -1;08432 -1;09022 -1;10699 -1;10925 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01268 P002.0651;04045 P002.0652;04315 P002.0653;05354 P002.0654;05955 P002.0655;05624 P002.0656;06565 P002.0657;08432 P002.0658;09022 P002.0659;06147 P002.0660;06567 P002.0661;08784 P002.0662;09023 P002.0663;09680 P002.0664;10261 P002.0665;10699 P002.0666;10925 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5350017) 67108864, degreeTerms% "01260 1;01264 -1;04932 -1;05355 -1;08286 -1;08433 -1;05354 -1;05955 -1;08784 -1;09023 -1;08285 -1;08783 -1;10407 -1;10700 -1;08432 -1;09022 -1;10699 -1;10925 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01264 P002.0680;04932 P002.0668;05354 P002.0654;05355 P002.0669;05955 P002.0655;08285 P002.0670;08432 P002.0658;08783 P002.0671;09022 P002.0659;08286 P002.0672;08784 P002.0662;08433 P002.0673;09023 P002.0663;10407 P002.0674;10699 P002.0666;10700 P002.0675;10925 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-919831) 33554432, degreeTerms% "01260 1;01262 -1;05151 -1;06144 -1;09550 -1;09681 -1;05624 -1;06565 -1;09680 -1;10261 -1;08285 -1;08783 -1;10407 -1;10700 -1;08432 -1;09022 -1;10699 -1;10925 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01262 P002.0651;05151 P002.0676;05624 P002.0656;06144 P002.0677;06565 P002.0657;08285 P002.0670;08432 P002.0658;08783 P002.0671;09022 P002.0659;09550 P002.0678;09680 P002.0664;09681 P002.0679;10261 P002.0665;10407 P002.0674;10699 P002.0666;10700 P002.0675;10925 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4626053) 67108864, degreeTerms% "05150 1;05156 -1;16295 -1;16955 -1;17046 -1;18537 -1;18141 -1;18874 -1;21974 -1;22595 -1;18238 -1;22206 -1;19079 -1;22783 -1;25684 -1;25896 -1;26045 -1;26808 -1;24149 -1;24217 -1;24730 -1;26433 -1;26502 -1;26612 -1;28126 -1;28247 -1;27430 -1;28305 -1;27739 -1;28424 -1;28524 -1;28645 -1;28766 -1;28910 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05156 R002.0854;16295 R002.0855;16955 R002.0856;17046 R002.0857;18537 R002.0858;18141 R002.0859;18874 R002.0860;21974 R002.0861;22595 R002.0862;18238 R002.0863;22206 R002.0864;19079 R002.0865;22783 R002.0866;25684 R002.0867;25896 R002.0868;26045 R002.0869;26808 R002.0870;24149 R002.0871;24217 R002.0872;24730 R002.0873;26433 R002.0874;26502 R002.0875;26612 R002.0876;28126 R002.0877;28247 R002.0878;27430 R002.0879;28305 R002.0880;27739 R002.0881;28424 R002.0882;28524 R002.0883;28645 R002.0884;28766 R002.0885;28910 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4634031) 67108864, degreeTerms% "05150 1;05155 -1;16419 -1;16955 -1;18391 -1;18537 -1;18436 -1;18874 -1;22527 -1;22595 -1;22064 -1;22206 -1;22692 -1;22783 -1;25849 -1;25896 -1;26742 -1;26808 -1;22148 -1;24217 -1;25742 -1;26433 -1;26073 -1;26612 -1;28181 -1;28247 -1;28274 -1;28305 -1;28358 -1;28424 -1;28579 -1;28645 -1;28832 -1;28910 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05155 R002.0854;16419 R002.0887;16955 R002.0856;18391 R002.0928;18537 R002.0858;18436 R002.0889;18874 R002.0860;22527 R002.0929;22595 R002.0862;22064 R002.0891;22206 R002.0864;22692 R002.0892;22783 R002.0866;25849 R002.0920;25896 R002.0868;26742 R002.0894;26808 R002.0870;22148 R002.0895;24217 R002.0872;25742 R002.0896;26433 R002.0874;26073 R002.0897;26612 R002.0876;28181 R002.0898;28247 R002.0878;28274 R002.0899;28305 R002.0880;28358 R002.0900;28424 R002.0882;28579 R002.0901;28645 R002.0884;28832 R002.0902;28910 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (477873) 16777216, degreeTerms% "05150 1;05154 -1;16705 -1;17046 -1;18391 -1;18537 -1;21838 -1;21974 -1;22527 -1;22595 -1;18950 -1;19079 -1;22692 -1;22783 -1;26001 -1;26045 -1;26742 -1;26808 -1;24491 -1;24730 -1;25742 -1;26433 -1;28092 -1;28126 -1;28181 -1;28247 -1;27484 -1;27739 -1;28358 -1;28424 -1;28700 -1;28766 -1;28832 -1;28910 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05154 R002.0854;16705 R002.0903;17046 R002.0857;18391 R002.0928;18537 R002.0858;21838 R002.0904;21974 R002.0861;22527 R002.0929;22595 R002.0862;18950 R002.0905;19079 R002.0865;22692 R002.0892;22783 R002.0866;26001 R002.0906;26045 R002.0869;26742 R002.0894;26808 R002.0870;24491 R002.0907;24730 R002.0873;25742 R002.0896;26433 R002.0874;28092 R002.0908;28126 R002.0877;28181 R002.0898;28247 R002.0878;27484 R002.0909;27739 R002.0881;28358 R002.0900;28424 R002.0882;28700 R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1931821) 67108864, degreeTerms% "05150 1;05153 -1;17937 -1;18141 -1;18436 -1;18874 -1;21838 -1;21974 -1;22527 -1;22595 -1;25631 -1;25684 -1;25849 -1;25896 -1;26001 -1;26045 -1;26742 -1;26808 -1;25961 -1;26502 -1;26073 -1;26612 -1;28092 -1;28126 -1;28181 -1;28247 -1;28469 -1;28524 -1;28579 -1;28645 -1;28700 -1;28766 -1;28832 -1;28910 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05153 R002.0854;17937 R002.0911;18141 R002.0859;18436 R002.0889;18874 R002.0860;21838 R002.0904;21974 R002.0861;22527 R002.0929;22595 R002.0862;25631 R002.0912;25684 R002.0867;25849 R002.0920;25896 R002.0868;26001 R002.0906;26045 R002.0869;26742 R002.0894;26808 R002.0870;25961 R002.0913;26502 R002.0875;26073 R002.0897;26612 R002.0876;28092 R002.0908;28126 R002.0877;28181 R002.0898;28247 R002.0878;28469 R002.0914;28524 R002.0883;28579 R002.0901;28645 R002.0884;28700 R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-192813) 67108864, degreeTerms% "05150 1;05152 -1;18007 -1;18238 -1;22064 -1;22206 -1;18950 -1;19079 -1;22692 -1;22783 -1;25631 -1;25684 -1;25849 -1;25896 -1;26001 -1;26045 -1;26742 -1;26808 -1;27405 -1;27430 -1;28274 -1;28305 -1;27484 -1;27739 -1;28358 -1;28424 -1;28469 -1;28524 -1;28579 -1;28645 -1;28700 -1;28766 -1;28832 -1;28910 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05152 R002.0854;18007 R002.0915;18238 R002.0863;22064 R002.0891;22206 R002.0864;18950 R002.0905;19079 R002.0865;22692 R002.0892;22783 R002.0866;25631 R002.0912;25684 R002.0867;25849 R002.0920;25896 R002.0868;26001 R002.0906;26045 R002.0869;26742 R002.0894;26808 R002.0870;27405 R002.0916;27430 R002.0879;28274 R002.0899;28305 R002.0880;27484 R002.0909;27739 R002.0881;28358 R002.0900;28424 R002.0882;28469 R002.0914;28524 R002.0883;28579 R002.0901;28645 R002.0884;28700 R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-642479) 67108864, degreeTerms% "05150 1;05151 -1;21787 -1;24149 -1;22148 -1;24217 -1;24491 -1;24730 -1;25742 -1;26433 -1;25961 -1;26502 -1;26073 -1;26612 -1;28092 -1;28126 -1;28181 -1;28247 -1;27405 -1;27430 -1;28274 -1;28305 -1;27484 -1;27739 -1;28358 -1;28424 -1;28469 -1;28524 -1;28579 -1;28645 -1;28700 -1;28766 -1;28832 -1;28910 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05151 R002.0854;21787 R002.0917;24149 R002.0871;22148 R002.0895;24217 R002.0872;24491 R002.0907;24730 R002.0873;25742 R002.0896;26433 R002.0874;25961 R002.0913;26502 R002.0875;26073 R002.0897;26612 R002.0876;28092 R002.0908;28126 R002.0877;28181 R002.0898;28247 R002.0878;27405 R002.0916;27430 R002.0879;28274 R002.0899;28305 R002.0880;27484 R002.0909;27739 R002.0881;28358 R002.0900;28424 R002.0882;28469 R002.0914;28524 R002.0883;28579 R002.0901;28645 R002.0884;28700 R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5636949) 67108864, degreeTerms% "05157 1;05163 -1;16296 -1;16957 -1;17048 -1;18539 -1;18142 -1;18875 -1;21975 -1;22596 -1;18240 -1;22209 -1;19082 -1;22787 -1;25685 -1;25897 -1;26047 -1;26809 -1;24155 -1;24223 -1;24733 -1;26440 -1;26510 -1;26620 -1;28127 -1;28248 -1;27434 -1;28307 -1;27743 -1;28425 -1;28525 -1;28646 -1;28767 -1;28911 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05163 R002.0854;16296 R002.0855;16957 R002.0856;17048 R002.0857;18539 R002.0858;18142 R002.0859;18875 R002.0860;21975 R002.0861;22596 R002.0862;18240 R002.0863;22209 R002.0864;19082 R002.0865;22787 R002.0866;25685 R002.0867;25897 R002.0868;26047 R002.0869;26809 R002.0870;24155 R002.0871;24223 R002.0872;24733 R002.0873;26440 R002.0874;26510 R002.0875;26620 R002.0876;28127 R002.0877;28248 R002.0878;27434 R002.0879;28307 R002.0880;27743 R002.0881;28425 R002.0882;28525 R002.0883;28646 R002.0884;28767 R002.0885;28911 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4905669) 67108864, degreeTerms% "05157 1;05162 -1;16425 -1;16957 -1;18401 -1;18539 -1;18449 -1;18875 -1;22539 -1;22596 -1;22066 -1;22209 -1;22695 -1;22787 -1;25850 -1;25897 -1;26743 -1;26809 -1;22161 -1;24223 -1;25757 -1;26440 -1;26080 -1;26620 -1;28182 -1;28248 -1;28276 -1;28307 -1;28359 -1;28425 -1;28580 -1;28646 -1;28833 -1;28911 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05162 R002.0854;16425 R002.0887;16957 R002.0856;18401 R002.0888;18539 R002.0858;18449 R002.0889;18875 R002.0860;22539 R002.0890;22596 R002.0862;22066 R002.0891;22209 R002.0864;22695 R002.0892;22787 R002.0866;25850 R002.0920;25897 R002.0868;26743 R002.0894;26809 R002.0870;22161 R002.0895;24223 R002.0872;25757 R002.0896;26440 R002.0874;26080 R002.0897;26620 R002.0876;28182 R002.0898;28248 R002.0878;28276 R002.0899;28307 R002.0880;28359 R002.0900;28425 R002.0882;28580 R002.0901;28646 R002.0884;28833 R002.0902;28911 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (675381) 16777216, degreeTerms% "05157 1;05161 -1;16720 -1;17048 -1;18401 -1;18539 -1;21839 -1;21975 -1;22539 -1;22596 -1;18952 -1;19082 -1;22695 -1;22787 -1;26005 -1;26047 -1;26743 -1;26809 -1;24509 -1;24733 -1;25757 -1;26440 -1;28093 -1;28127 -1;28182 -1;28248 -1;27498 -1;27743 -1;28359 -1;28425 -1;28701 -1;28767 -1;28833 -1;28911 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05161 R002.0854;16720 R002.0903;17048 R002.0857;18401 R002.0888;18539 R002.0858;21839 R002.0904;21975 R002.0861;22539 R002.0890;22596 R002.0862;18952 R002.0905;19082 R002.0865;22695 R002.0892;22787 R002.0866;26005 R002.0906;26047 R002.0869;26743 R002.0894;26809 R002.0870;24509 R002.0907;24733 R002.0873;25757 R002.0896;26440 R002.0874;28093 R002.0908;28127 R002.0877;28182 R002.0898;28248 R002.0878;27498 R002.0909;27743 R002.0881;28359 R002.0900;28425 R002.0882;28701 R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2768701) 67108864, degreeTerms% "05157 1;05160 -1;17938 -1;18142 -1;18449 -1;18875 -1;21839 -1;21975 -1;22539 -1;22596 -1;25629 -1;25685 -1;25850 -1;25897 -1;26005 -1;26047 -1;26743 -1;26809 -1;25966 -1;26510 -1;26080 -1;26620 -1;28093 -1;28127 -1;28182 -1;28248 -1;28470 -1;28525 -1;28580 -1;28646 -1;28701 -1;28767 -1;28833 -1;28911 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05160 R002.0854;17938 R002.0911;18142 R002.0859;18449 R002.0889;18875 R002.0860;21839 R002.0904;21975 R002.0861;22539 R002.0890;22596 R002.0862;25629 R002.0927;25685 R002.0867;25850 R002.0920;25897 R002.0868;26005 R002.0906;26047 R002.0869;26743 R002.0894;26809 R002.0870;25966 R002.0913;26510 R002.0875;26080 R002.0897;26620 R002.0876;28093 R002.0908;28127 R002.0877;28182 R002.0898;28248 R002.0878;28470 R002.0914;28525 R002.0883;28580 R002.0901;28646 R002.0884;28701 R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1797125) 67108864, degreeTerms% "05157 1;05159 -1;18005 -1;18240 -1;22066 -1;22209 -1;18952 -1;19082 -1;22695 -1;22787 -1;25629 -1;25685 -1;25850 -1;25897 -1;26005 -1;26047 -1;26743 -1;26809 -1;27409 -1;27434 -1;28276 -1;28307 -1;27498 -1;27743 -1;28359 -1;28425 -1;28470 -1;28525 -1;28580 -1;28646 -1;28701 -1;28767 -1;28833 -1;28911 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05159 R002.0854;18005 R002.0915;18240 R002.0863;22066 R002.0891;22209 R002.0864;18952 R002.0905;19082 R002.0865;22695 R002.0892;22787 R002.0866;25629 R002.0927;25685 R002.0867;25850 R002.0920;25897 R002.0868;26005 R002.0906;26047 R002.0869;26743 R002.0894;26809 R002.0870;27409 R002.0916;27434 R002.0879;28276 R002.0899;28307 R002.0880;27498 R002.0909;27743 R002.0881;28359 R002.0900;28425 R002.0882;28470 R002.0914;28525 R002.0883;28580 R002.0901;28646 R002.0884;28701 R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4507667) 67108864, degreeTerms% "05157 1;05158 -1;21788 -1;24155 -1;22161 -1;24223 -1;24509 -1;24733 -1;25757 -1;26440 -1;25966 -1;26510 -1;26080 -1;26620 -1;28093 -1;28127 -1;28182 -1;28248 -1;27409 -1;27434 -1;28276 -1;28307 -1;27498 -1;27743 -1;28359 -1;28425 -1;28470 -1;28525 -1;28580 -1;28646 -1;28701 -1;28767 -1;28833 -1;28911 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05158 R002.0854;21788 R002.0921;24155 R002.0871;22161 R002.0895;24223 R002.0872;24509 R002.0907;24733 R002.0873;25757 R002.0896;26440 R002.0874;25966 R002.0913;26510 R002.0875;26080 R002.0897;26620 R002.0876;28093 R002.0908;28127 R002.0877;28182 R002.0898;28248 R002.0878;27409 R002.0916;27434 R002.0879;28276 R002.0899;28307 R002.0880;27498 R002.0909;27743 R002.0881;28359 R002.0900;28425 R002.0882;28470 R002.0914;28525 R002.0883;28580 R002.0901;28646 R002.0884;28701 R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (3361291) 67108864, degreeTerms% "00426 1;00438 -1;00975 -1;01646 -1;01642 -1;02378 -1;02480 -1;02989 -1;02980 -1;03495 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00438 P001.0481;00975 P001.0523;01642 P001.0524;01646 P001.0525;02378 P001.0526;02480 P001.0577;02980 P001.0528;02989 P001.0570;03495 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-17645233) 67108864, degreeTerms% "00426 1;00429 -1;01232 -1;01646 -1;02171 -1;02378 -1;02685 -1;02989 -1;03249 -1;03495 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00429 P001.0481;01232 P001.0580;01646 P001.0525;02171 P001.0532;02378 P001.0526;02685 P001.0536;02989 P001.0570;03249 P001.0534;03495 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05104
end
