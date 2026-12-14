module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3166419) 33554432, degreeTerms% "00623 1;00630 -1;01552 -1;01802 -1;02834 -2;03387 -2;03544 -1;03726 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00630 P001.0478;01552 P002.0776;01802 P002.0769;02834 P002.0817;03387 P002.0771;02834 P002.0820;03387 P002.0773;03544 P002.0813;03726 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2783309) 33554432, degreeTerms% "00623 1;00627 -1;01685 -1;01802 -1;03044 -2;03387 -2;03623 -1;03726 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00627 P001.0478;01685 P002.0768;01802 P002.0769;03044 P002.0770;03387 P002.0771;03044 P002.0772;03387 P002.0773;03623 P002.0774;03726 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3529287) 67108864, degreeTerms% "00623 1;00624 -1;02117 -1;02834 -1;03044 -1;03387 -1;03153 -1;03544 -1;03623 -1;03726 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00624 P001.0604;02117 P002.0780;02834 P002.0817;03044 P002.0770;03387 P002.0771;03153 P002.0781;03544 P002.0813;03623 P002.0774;03726 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3529287) 67108864, degreeTerms% "00623 1;00624 -1;02117 -1;02834 -1;03044 -1;03387 -1;03153 -1;03544 -1;03623 -1;03726 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00624 P001.0604;02117 P002.0780;02834 P002.0817;03044 P002.0770;03387 P002.0771;03153 P002.0781;03544 P002.0813;03623 P002.0774;03726 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (68599) 8388608, degreeTerms% "01541 1;01552 -1;04156 -1;04400 -1;05698 -2;06868 -2;08484 -1;09408 -1;07362 -1;07988 -1;10117 -2;10799 -2;11347 -1;11687 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01552 P002.0776;04156 P002.0782;04400 P002.0783;05698 P002.0823;06868 P002.0785;05698 P002.0824;06868 P002.0787;08484 P002.0815;09408 P002.0789;07362 P002.0790;07988 P002.0791;10117 P002.0827;10799 P002.0828;10117 P002.0825;10799 P002.0826;11347 P002.0796;11687 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1168491) 33554432, degreeTerms% "01541 1;01548 -1;04279 -1;04400 -1;06466 -2;06868 -2;09224 -1;09408 -1;07685 -1;07988 -1;10488 -2;10799 -2;11532 -1;11687 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01548 P002.0776;04279 P002.0798;04400 P002.0783;06466 P002.0799;06868 P002.0785;06466 P002.0800;06868 P002.0787;09224 P002.0801;09408 P002.0789;07685 P002.0802;07988 P002.0791;10488 P002.0803;10799 P002.0828;10488 P002.0804;10799 P002.0826;11532 P002.0805;11687 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3949109) 67108864, degreeTerms% "01541 1;01544 -1;05227 -1;05698 -1;06466 -1;06868 -1;08344 -1;08484 -1;09224 -1;09408 -1;09869 -1;10117 -1;10488 -1;10799 -1;11122 -1;11347 -1;11532 -1;11687 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01544 P002.0806;05227 P002.0807;05698 P002.0823;06466 P002.0799;06868 P002.0785;08344 P002.0808;08484 P002.0815;09224 P002.0801;09408 P002.0789;09869 P002.0809;10117 P002.0827;10488 P002.0803;10799 P002.0828;11122 P002.0810;11347 P002.0796;11532 P002.0805;11687 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3949109) 67108864, degreeTerms% "01541 1;01544 -1;05227 -1;05698 -1;06466 -1;06868 -1;08344 -1;08484 -1;09224 -1;09408 -1;09869 -1;10117 -1;10488 -1;10799 -1;11122 -1;11347 -1;11532 -1;11687 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01544 P002.0806;05227 P002.0807;05698 P002.0823;06466 P002.0799;06868 P002.0785;08344 P002.0808;08484 P002.0815;09224 P002.0801;09408 P002.0789;09869 P002.0809;10117 P002.0827;10488 P002.0803;10799 P002.0828;11122 P002.0810;11347 P002.0796;11532 P002.0805;11687 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1966971) 33554432, degreeTerms% "01541 1;01542 -1;07162 -1;07362 -1;07685 -1;07988 -1;09869 -2;10117 -2;10488 -2;10799 -2;11122 -1;11347 -1;11532 -1;11687 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01542 P002.0776;07162 P002.0811;07362 P002.0790;07685 P002.0802;07988 P002.0791;09869 P002.0809;10117 P002.0827;10488 P002.0803;10799 P002.0828;09869 P002.0812;10117 P002.0825;10488 P002.0804;10799 P002.0826;11122 P002.0810;11347 P002.0796;11532 P002.0805;11687 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (156063) 67108864, degreeTerms% "01557 1;01572 -1;04161 -1;04406 -1;05712 -1;06875 -1;05752 -1;06916 -1;08494 -1;09413 -1;07336 -1;07955 -1;10117 -1;10799 -1;10145 -1;10832 -1;11353 -1;11693 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01572 P002.0776;04161 P002.0782;04406 P002.0783;05712 P002.0823;06875 P002.0785;05752 P002.0824;06916 P002.0787;08494 P002.0815;09413 P002.0789;07336 P002.0790;07955 P002.0791;10117 P002.0792;10799 P002.0793;10145 P002.0794;10832 P002.0795;11353 P002.0796;11693 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4795645) 67108864, degreeTerms% "01557 1;01567 -1;04285 -1;04406 -1;06473 -1;06875 -1;06515 -1;06916 -1;09230 -1;09413 -1;07654 -1;07955 -1;10481 -1;10799 -1;10537 -1;10832 -1;11538 -1;11693 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01567 P002.0776;04285 P002.0798;04406 P002.0783;06473 P002.0799;06875 P002.0785;06515 P002.0800;06916 P002.0787;09230 P002.0801;09413 P002.0789;07654 P002.0802;07955 P002.0791;10481 P002.0803;10799 P002.0793;10537 P002.0804;10832 P002.0795;11538 P002.0805;11693 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4986605) 67108864, degreeTerms% "01557 1;01563 -1;05234 -1;05712 -1;06473 -1;06875 -1;08357 -1;08494 -1;09230 -1;09413 -1;09862 -1;10117 -1;10481 -1;10799 -1;11128 -1;11353 -1;11538 -1;11693 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01563 P002.0776;05234 P002.0807;05712 P002.0823;06473 P002.0799;06875 P002.0785;08357 P002.0808;08494 P002.0815;09230 P002.0801;09413 P002.0789;09862 P002.0809;10117 P002.0792;10481 P002.0803;10799 P002.0793;11128 P002.0810;11353 P002.0796;11538 P002.0805;11693 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-925049) 8388608, degreeTerms% "01557 1;01560 -1;05311 -1;05752 -1;06515 -1;06916 -1;08357 -1;08494 -1;09230 -1;09413 -1;09911 -1;10145 -1;10537 -1;10832 -1;11128 -1;11353 -1;11538 -1;11693 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01560 P002.0776;05311 P002.0816;05752 P002.0824;06515 P002.0800;06916 P002.0787;08357 P002.0808;08494 P002.0815;09230 P002.0801;09413 P002.0789;09911 P002.0812;10145 P002.0794;10537 P002.0804;10832 P002.0795;11128 P002.0810;11353 P002.0796;11538 P002.0805;11693 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-496617) 16777216, degreeTerms% "01557 1;01558 -1;07135 -1;07336 -1;07654 -1;07955 -1;09862 -1;10117 -1;10481 -1;10799 -1;09911 -1;10145 -1;10537 -1;10832 -1;11128 -1;11353 -1;11538 -1;11693 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01558 P002.0776;07135 P002.0811;07336 P002.0790;07654 P002.0802;07955 P002.0791;09862 P002.0809;10117 P002.0792;10481 P002.0803;10799 P002.0793;09911 P002.0812;10145 P002.0794;10537 P002.0804;10832 P002.0795;11128 P002.0810;11353 P002.0796;11538 P002.0805;11693 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1928241) 33554432, degreeTerms% "00644 1;00650 -1;01593 -1;01814 -1;02876 -1;03403 -1;03015 -1;03487 -1;03576 -1;03740 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00650 P001.0478;01593 P002.0768;01814 P002.0769;02876 P002.0821;03403 P002.0771;03015 P002.0829;03487 P002.0773;03576 P002.0822;03740 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1847301) 67108864, degreeTerms% "00644 1;00654 -1;01588 -1;01814 -1;02867 -1;03403 -1;03006 -1;03487 -1;03564 -1;03740 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00654 P001.0478;01588 P002.0776;01814 P002.0769;02867 P002.0817;03403 P002.0771;03006 P002.0820;03487 P002.0773;03564 P002.0813;03740 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1313465) 33554432, degreeTerms% "00644 1;00647 -1;02055 -1;02876 -1;02867 -1;03403 -1;03113 -1;03576 -1;03564 -1;03740 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00647 P001.0478;02055 P002.0780;02867 P002.0817;02876 P002.0821;03403 P002.0771;03113 P002.0781;03564 P002.0813;03576 P002.0822;03740 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1496121) 33554432, degreeTerms% "00644 1;00645 -1;02266 -1;03015 -1;03006 -1;03487 -1;03113 -1;03576 -1;03564 -1;03740 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00645 P001.0478;02266 P002.0814;03006 P002.0820;03015 P002.0829;03487 P002.0773;03113 P002.0781;03564 P002.0813;03576 P002.0822;03740 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-814555) 33554432, degreeTerms% "01578 1;01593 -1;04168 -1;04412 -1;05719 -1;06882 -1;05773 -1;06929 -1;08500 -1;09425 -1;07367 -1;08001 -1;10124 -1;10811 -1;10171 -1;10865 -1;11381 -1;11718 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01593 P002.0776;04168 P002.0782;04412 P002.0783;05719 P002.0823;06882 P002.0785;05773 P002.0824;06929 P002.0787;08500 P002.0815;09425 P002.0789;07367 P002.0790;08001 P002.0791;10124 P002.0792;10811 P002.0793;10171 P002.0825;10865 P002.0826;11381 P002.0796;11718 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (518307) 67108864, degreeTerms% "01578 1;01588 -1;04292 -1;04412 -1;06480 -1;06882 -1;06536 -1;06929 -1;09244 -1;09425 -1;07691 -1;08001 -1;10502 -1;10811 -1;10600 -1;10865 -1;11563 -1;11718 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01588 P002.0776;04292 P002.0798;04412 P002.0783;06480 P002.0799;06882 P002.0785;06536 P002.0800;06929 P002.0787;09244 P002.0801;09425 P002.0789;07691 P002.0802;08001 P002.0791;10502 P002.0803;10811 P002.0793;10600 P002.0804;10865 P002.0826;11563 P002.0805;11718 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (505173) 67108864, degreeTerms% "01578 1;01584 -1;05241 -1;05719 -1;06480 -1;06882 -1;08364 -1;08500 -1;09244 -1;09425 -1;09876 -1;10124 -1;10502 -1;10811 -1;11156 -1;11381 -1;11563 -1;11718 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01584 P002.0776;05241 P002.0807;05719 P002.0823;06480 P002.0799;06882 P002.0785;08364 P002.0808;08500 P002.0815;09244 P002.0801;09425 P002.0789;09876 P002.0809;10124 P002.0792;10502 P002.0803;10811 P002.0793;11156 P002.0810;11381 P002.0796;11563 P002.0805;11718 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (375381) 16777216, degreeTerms% "01578 1;01581 -1;05332 -1;05773 -1;06536 -1;06929 -1;08364 -1;08500 -1;09244 -1;09425 -1;09960 -1;10171 -1;10600 -1;10865 -1;11156 -1;11381 -1;11563 -1;11718 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01581 P002.0776;05332 P002.0816;05773 P002.0824;06536 P002.0800;06929 P002.0787;08364 P002.0808;08500 P002.0815;09244 P002.0801;09425 P002.0789;09960 P002.0812;10171 P002.0825;10600 P002.0804;10865 P002.0826;11156 P002.0810;11381 P002.0796;11563 P002.0805;11718 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (654521) 16777216, degreeTerms% "01578 1;01579 -1;07168 -1;07367 -1;07691 -1;08001 -1;09876 -1;10124 -1;10502 -1;10811 -1;09960 -1;10171 -1;10600 -1;10865 -1;11156 -1;11381 -1;11563 -1;11718 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01579 P002.0776;07168 P002.0811;07367 P002.0790;07691 P002.0802;08001 P002.0791;09876 P002.0809;10124 P002.0792;10502 P002.0803;10811 P002.0793;09960 P002.0812;10171 P002.0825;10600 P002.0804;10865 P002.0826;11156 P002.0810;11381 P002.0796;11563 P002.0805;11718 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-17726011) 67108864, degreeTerms% "00664 1;00670 -1;01614 -1;01826 -1;02918 -1;03437 -1;02973 -1;03432 -1;03597 -1;03753 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00670 P001.0478;01614 P002.0830;01826 P002.0769;02973 P002.0821;03432 P002.0771;02918 P002.0829;03437 P002.0831;03597 P002.0832;03753 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4267193) 67108864, degreeTerms% "00664 1;00674 -1;01609 -1;01826 -1;02964 -1;03437 -1;02909 -1;03432 -1;03585 -1;03753 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00674 P001.0478;01609 P002.0776;01826 P002.0769;02909 P002.0817;03432 P002.0771;02964 P002.0820;03437 P002.0831;03585 P002.0813;03753 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-7635841) 16777216, degreeTerms% "00664 1;00665 -1;02138 -1;02918 -1;02964 -1;03437 -1;03166 -1;03597 -1;03585 -1;03753 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00665 P001.0478;02138 P002.0833;02964 P002.0820;02918 P002.0829;03437 P002.0831;03166 P002.0781;03585 P002.0813;03597 P002.0832;03753 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1514557) 33554432, degreeTerms% "00664 1;00667 -1;02134 -1;02973 -1;02909 -1;03432 -1;03166 -1;03597 -1;03585 -1;03753 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00667 P001.0478;02134 P002.0780;02909 P002.0817;02973 P002.0821;03432 P002.0771;03166 P002.0781;03585 P002.0813;03597 P002.0832;03753 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1952459) 67108864, degreeTerms% "01599 1;01614 -1;04174 -1;04418 -1;05733 -1;06896 -1;05759 -1;06922 -1;08507 -1;09432 -1;07373 -1;08008 -1;10131 -1;10818 -1;10164 -1;10858 -1;11388 -1;11725 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01614 P002.0776;04174 P002.0782;04418 P002.0783;05733 P002.0823;06896 P002.0785;05759 P002.0824;06922 P002.0787;08507 P002.0815;09432 P002.0789;07373 P002.0790;08008 P002.0791;10131 P002.0792;10818 P002.0793;10164 P002.0825;10858 P002.0826;11388 P002.0796;11725 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-106053) 4194304, degreeTerms% "01599 1;01609 -1;04297 -1;04418 -1;06494 -1;06896 -1;06522 -1;06922 -1;09251 -1;09432 -1;07696 -1;08008 -1;10509 -1;10818 -1;10593 -1;10858 -1;11570 -1;11725 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01609 P002.0776;04297 P002.0798;04418 P002.0783;06494 P002.0799;06896 P002.0785;06522 P002.0800;06922 P002.0787;09251 P002.0801;09432 P002.0789;07696 P002.0802;08008 P002.0791;10509 P002.0803;10818 P002.0793;10593 P002.0804;10858 P002.0826;11570 P002.0805;11725 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-592061) 67108864, degreeTerms% "01599 1;01605 -1;05255 -1;05733 -1;06494 -1;06896 -1;08378 -1;08507 -1;09251 -1;09432 -1;09883 -1;10131 -1;10509 -1;10818 -1;11163 -1;11388 -1;11570 -1;11725 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01605 P002.0776;05255 P002.0807;05733 P002.0823;06494 P002.0799;06896 P002.0785;08378 P002.0808;08507 P002.0815;09251 P002.0801;09432 P002.0789;09883 P002.0809;10131 P002.0792;10509 P002.0803;10818 P002.0793;11163 P002.0810;11388 P002.0796;11570 P002.0805;11725 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (834683) 33554432, degreeTerms% "01599 1;01602 -1;05318 -1;05759 -1;06522 -1;06922 -1;08378 -1;08507 -1;09251 -1;09432 -1;09953 -1;10164 -1;10593 -1;10858 -1;11163 -1;11388 -1;11570 -1;11725 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01602 P002.0776;05318 P002.0816;05759 P002.0824;06522 P002.0800;06922 P002.0787;08378 P002.0808;08507 P002.0815;09251 P002.0801;09432 P002.0789;09953 P002.0812;10164 P002.0825;10593 P002.0804;10858 P002.0826;11163 P002.0810;11388 P002.0796;11570 P002.0805;11725 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1703571) 67108864, degreeTerms% "01599 1;01600 -1;07175 -1;07373 -1;07696 -1;08008 -1;09883 -1;10131 -1;10509 -1;10818 -1;09953 -1;10164 -1;10593 -1;10858 -1;11163 -1;11388 -1;11570 -1;11725 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01600 P002.0776;07175 P002.0811;07373 P002.0790;07696 P002.0802;08008 P002.0791;09883 P002.0809;10131 P002.0792;10509 P002.0803;10818 P002.0793;09953 P002.0812;10164 P002.0825;10593 P002.0804;10858 P002.0826;11163 P002.0810;11388 P002.0796;11570 P002.0805;11725 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-986553) 33554432, degreeTerms% "01620 1;01631 -1;04180 -1;04425 -1;05780 -2;06941 -2;08514 -1;09439 -1;07325 -1;07949 -1;10138 -2;10825 -2;11395 -1;11732 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01631 P002.0776;04180 P002.0782;04425 P002.0783;05780 P002.0784;06941 P002.0785;05780 P002.0786;06941 P002.0787;08514 P002.0815;09439 P002.0789;07325 P002.0790;07949 P002.0791;10138 P002.0792;10825 P002.0793;10138 P002.0794;10825 P002.0795;11395 P002.0796;11732 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1468055) 67108864, degreeTerms% "01620 1;01627 -1;04308 -1;04425 -1;06550 -2;06941 -2;09272 -1;09439 -1;07648 -1;07949 -1;10530 -2;10825 -2;11577 -1;11732 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01627 P002.0776;04308 P002.0798;04425 P002.0783;06550 P002.0799;06941 P002.0785;06550 P002.0800;06941 P002.0787;09272 P002.0801;09439 P002.0789;07648 P002.0802;07949 P002.0791;10530 P002.0803;10825 P002.0793;10530 P002.0804;10825 P002.0795;11577 P002.0805;11732 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2191831) 33554432, degreeTerms% "01620 1;01623 -1;05339 -1;05780 -1;06550 -1;06941 -1;08418 -1;08514 -1;09272 -1;09439 -1;09904 -1;10138 -1;10530 -1;10825 -1;11170 -1;11395 -1;11577 -1;11732 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01623 P002.0806;05339 P002.0807;05780 P002.0784;06550 P002.0799;06941 P002.0785;08418 P002.0808;08514 P002.0815;09272 P002.0801;09439 P002.0789;09904 P002.0809;10138 P002.0792;10530 P002.0803;10825 P002.0793;11170 P002.0810;11395 P002.0796;11577 P002.0805;11732 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2191831) 33554432, degreeTerms% "01620 1;01623 -1;05339 -1;05780 -1;06550 -1;06941 -1;08418 -1;08514 -1;09272 -1;09439 -1;09904 -1;10138 -1;10530 -1;10825 -1;11170 -1;11395 -1;11577 -1;11732 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01623 P002.0806;05339 P002.0807;05780 P002.0784;06550 P002.0799;06941 P002.0785;08418 P002.0808;08514 P002.0815;09272 P002.0801;09439 P002.0789;09904 P002.0809;10138 P002.0792;10530 P002.0803;10825 P002.0793;11170 P002.0810;11395 P002.0796;11577 P002.0805;11732 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2117719) 67108864, degreeTerms% "01620 1;01621 -1;07129 -1;07325 -1;07648 -1;07949 -1;09904 -2;10138 -2;10530 -2;10825 -2;11170 -1;11395 -1;11577 -1;11732 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01621 P002.0776;07129 P002.0811;07325 P002.0790;07648 P002.0802;07949 P002.0791;09904 P002.0809;10138 P002.0792;10530 P002.0803;10825 P002.0793;09904 P002.0812;10138 P002.0794;10530 P002.0804;10825 P002.0795;11170 P002.0810;11395 P002.0796;11577 P002.0805;11732 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3005003) 67108864, degreeTerms% "01636 1;01651 -1;04191 -1;04430 -1;05785 -1;06947 -1;05790 -1;06954 -1;08518 -1;09449 -1;07343 -1;07968 -1;10150 -1;10844 -1;10157 -1;10851 -1;11414 -1;11743 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01651 P002.0776;04191 P002.0782;04430 P002.0783;05785 P002.0784;06947 P002.0785;05790 P002.0786;06954 P002.0787;08518 P002.0815;09449 P002.0789;07343 P002.0790;07968 P002.0791;10150 P002.0792;10844 P002.0793;10157 P002.0794;10851 P002.0795;11414 P002.0796;11743 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-9083761) 67108864, degreeTerms% "01636 1;01646 -1;04301 -1;04430 -1;06557 -1;06947 -1;06571 -1;06954 -1;09284 -1;09449 -1;07665 -1;07968 -1;10551 -1;10844 -1;10558 -1;10851 -1;11588 -1;11743 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01646 P002.0776;04301 P002.0818;04430 P002.0783;06557 P002.0799;06947 P002.0785;06571 P002.0800;06954 P002.0787;09284 P002.0801;09449 P002.0789;07665 P002.0802;07968 P002.0791;10551 P002.0803;10844 P002.0793;10558 P002.0804;10851 P002.0795;11588 P002.0805;11743 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-855077) 33554432, degreeTerms% "01636 1;01642 -1;05346 -1;05785 -1;06557 -1;06947 -1;08424 -1;08518 -1;09284 -1;09449 -1;09918 -1;10150 -1;10551 -1;10844 -1;11189 -1;11414 -1;11588 -1;11743 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01642 P002.0776;05346 P002.0807;05785 P002.0784;06557 P002.0799;06947 P002.0785;08424 P002.0808;08518 P002.0815;09284 P002.0801;09449 P002.0789;09918 P002.0809;10150 P002.0792;10551 P002.0803;10844 P002.0793;11189 P002.0810;11414 P002.0796;11588 P002.0805;11743 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-17281883) 67108864, degreeTerms% "01636 1;01639 -1;05360 -1;05790 -1;06571 -1;06954 -1;08424 -1;08518 -1;09284 -1;09449 -1;09925 -1;10157 -1;10558 -1;10851 -1;11189 -1;11414 -1;11588 -1;11743 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01639 P002.0776;05360 P002.0816;05790 P002.0786;06571 P002.0800;06954 P002.0787;08424 P002.0808;08518 P002.0815;09284 P002.0801;09449 P002.0789;09925 P002.0812;10157 P002.0794;10558 P002.0804;10851 P002.0795;11189 P002.0810;11414 P002.0796;11588 P002.0805;11743 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (836805) 67108864, degreeTerms% "01636 1;01637 -1;07142 -1;07343 -1;07665 -1;07968 -1;09918 -1;10150 -1;10551 -1;10844 -1;09925 -1;10157 -1;10558 -1;10851 -1;11189 -1;11414 -1;11588 -1;11743 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01637 P002.0776;07142 P002.0811;07343 P002.0790;07665 P002.0802;07968 P002.0791;09918 P002.0809;10150 P002.0792;10551 P002.0803;10844 P002.0793;09925 P002.0812;10157 P002.0794;10558 P002.0804;10851 P002.0795;11189 P002.0810;11414 P002.0796;11588 P002.0805;11743 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2726189) 67108864, degreeTerms% "00585 1;00591 -1;01672 -1;01782 -1;03030 -1;03345 -1;03070 -1;03471 -1;03612 -1;03708 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00591 P001.0478;01672 P002.0768;01782 P002.0769;03030 P002.0770;03345 P002.0771;03070 P002.0772;03471 P002.0773;03612 P002.0822;03708 P002.0834"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1297827) 33554432, degreeTerms% "00585 1;00601 -1;01530 -1;01782 -1;02791 -1;03345 -1;02930 -1;03471 -1;03521 -1;03708 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00601 P001.0478;01530 P002.0776;01782 P002.0769;02791 P002.0817;03345 P002.0771;02930 P002.0820;03471 P002.0773;03521 P002.0835;03708 P002.0834"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2536507) 67108864, degreeTerms% "00585 1;00588 -1;02034 -1;03030 -1;02791 -1;03345 -1;03092 -1;03612 -1;03521 -1;03708 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00588 P001.0478;02034 P002.0780;02791 P002.0817;03030 P002.0770;03345 P002.0771;03092 P002.0781;03521 P002.0835;03612 P002.0822;03708 P002.0834"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4802853) 67108864, degreeTerms% "00585 1;00586 -1;02245 -1;03070 -1;02930 -1;03471 -1;03092 -1;03612 -1;03521 -1;03708 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00586 P001.0478;02245 P002.0814;02930 P002.0820;03070 P002.0772;03471 P002.0773;03092 P002.0781;03521 P002.0835;03612 P002.0822;03708 P002.0834"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-313537) 16777216, degreeTerms% "01657 1;01672 -1;04198 -1;04436 -1;05797 -1;06966 -1;05809 -1;06993 -1;08523 -1;09468 -1;07385 -1;08041 -1;10178 -1;10891 -1;10204 -1;10917 -1;11468 -1;11750 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01672 P002.0776;04198 P002.0782;04436 P002.0783;05797 P002.0784;06966 P002.0785;05809 P002.0786;06993 P002.0787;08523 P002.0815;09468 P002.0789;07385 P002.0790;08041 P002.0791;10178 P002.0792;10891 P002.0793;10204 P002.0794;10917 P002.0795;11468 P002.0796;11750 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-862339) 67108864, degreeTerms% "01657 1;01667 -1;04272 -1;04436 -1;06585 -1;06966 -1;06634 -1;06993 -1;09318 -1;09468 -1;07678 -1;08041 -1;10656 -1;10891 -1;10684 -1;10917 -1;11595 -1;11750 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01667 P002.0776;04272 P002.0818;04436 P002.0783;06585 P002.0799;06966 P002.0785;06634 P002.0800;06993 P002.0787;09318 P002.0801;09468 P002.0789;07678 P002.0819;08041 P002.0791;10656 P002.0803;10891 P002.0793;10684 P002.0804;10917 P002.0795;11595 P002.0805;11750 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (643917) 33554432, degreeTerms% "01657 1;01663 -1;05367 -1;05797 -1;06585 -1;06966 -1;08438 -1;08523 -1;09318 -1;09468 -1;09981 -1;10178 -1;10656 -1;10891 -1;11243 -1;11468 -1;11595 -1;11750 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01663 P002.0776;05367 P002.0807;05797 P002.0784;06585 P002.0799;06966 P002.0785;08438 P002.0808;08523 P002.0815;09318 P002.0801;09468 P002.0789;09981 P002.0809;10178 P002.0792;10656 P002.0803;10891 P002.0793;11243 P002.0810;11468 P002.0796;11595 P002.0805;11750 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (189699) 67108864, degreeTerms% "01657 1;01660 -1;05402 -1;05809 -1;06634 -1;06993 -1;08438 -1;08523 -1;09318 -1;09468 -1;10009 -1;10204 -1;10684 -1;10917 -1;11243 -1;11468 -1;11595 -1;11750 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01660 P002.0776;05402 P002.0816;05809 P002.0786;06634 P002.0800;06993 P002.0787;08438 P002.0808;08523 P002.0815;09318 P002.0801;09468 P002.0789;10009 P002.0812;10204 P002.0794;10684 P002.0804;10917 P002.0795;11243 P002.0810;11468 P002.0796;11595 P002.0805;11750 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1852305) 67108864, degreeTerms% "01657 1;01658 -1;07189 -1;07385 -1;07678 -1;08041 -1;09981 -1;10178 -1;10656 -1;10891 -1;10009 -1;10204 -1;10684 -1;10917 -1;11243 -1;11468 -1;11595 -1;11750 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01658 P002.0776;07189 P002.0811;07385 P002.0790;07678 P002.0819;08041 P002.0791;09981 P002.0809;10178 P002.0792;10656 P002.0803;10891 P002.0793;10009 P002.0812;10204 P002.0794;10684 P002.0804;10917 P002.0795;11243 P002.0810;11468 P002.0796;11595 P002.0805;11750 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4630793) 67108864, degreeTerms% "00616 1;00620 -1;01689 -1;01798 -1;03049 -2;03382 -2;03627 -1;03722 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00620 P001.0478;01689 P002.0768;01798 P002.0769;03049 P002.0770;03382 P002.0771;03049 P002.0772;03382 P002.0773;03627 P002.0774;03722 P002.0834"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-851) 33554432, degreeTerms% "00616 1;00627 -1;01548 -1;01798 -1;02825 -2;03382 -2;03537 -1;03722 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00627 P001.0478;01548 P002.0776;01798 P002.0769;02825 P002.0817;03382 P002.0771;02825 P002.0820;03382 P002.0773;03537 P002.0835;03722 P002.0834"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-823735) 33554432, degreeTerms% "00616 1;00617 -1;02113 -1;03049 -1;02825 -1;03382 -1;03150 -1;03627 -1;03537 -1;03722 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00617 P001.0604;02113 P002.0780;02825 P002.0817;03049 P002.0770;03382 P002.0771;03150 P002.0781;03537 P002.0835;03627 P002.0774;03722 P002.0834"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-823735) 33554432, degreeTerms% "00616 1;00617 -1;02113 -1;03049 -1;02825 -1;03382 -1;03150 -1;03627 -1;03537 -1;03722 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00617 P001.0604;02113 P002.0780;02825 P002.0817;03049 P002.0770;03382 P002.0771;03150 P002.0781;03537 P002.0835;03627 P002.0774;03722 P002.0834"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1388907) 67108864, degreeTerms% "01678 1;01689 -1;04204 -1;04442 -1;05802 -2;06979 -2;08528 -1;09475 -1;07391 -1;08048 -1;10185 -2;10898 -2;11475 -1;11756 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01689 P002.0776;04204 P002.0782;04442 P002.0783;05802 P002.0784;06979 P002.0785;05802 P002.0786;06979 P002.0787;08528 P002.0788;09475 P002.0789;07391 P002.0790;08048 P002.0791;10185 P002.0792;10898 P002.0793;10185 P002.0794;10898 P002.0795;11475 P002.0796;11756 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (507529) 33554432, degreeTerms% "01678 1;01685 -1;04279 -1;04442 -1;06599 -2;06979 -2;09325 -1;09475 -1;07685 -1;08048 -1;10663 -2;10898 -2;11601 -1;11756 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01685 P002.0776;04279 P002.0818;04442 P002.0783;06599 P002.0799;06979 P002.0785;06599 P002.0800;06979 P002.0787;09325 P002.0801;09475 P002.0789;07685 P002.0819;08048 P002.0791;10663 P002.0803;10898 P002.0793;10663 P002.0804;10898 P002.0795;11601 P002.0805;11756 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1136293) 67108864, degreeTerms% "01678 1;01681 -1;05381 -1;05802 -1;06599 -1;06979 -1;08452 -1;08528 -1;09325 -1;09475 -1;09988 -1;10185 -1;10663 -1;10898 -1;11250 -1;11475 -1;11601 -1;11756 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01681 P002.0806;05381 P002.0807;05802 P002.0784;06599 P002.0799;06979 P002.0785;08452 P002.0808;08528 P002.0788;09325 P002.0801;09475 P002.0789;09988 P002.0809;10185 P002.0792;10663 P002.0803;10898 P002.0793;11250 P002.0810;11475 P002.0796;11601 P002.0805;11756 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1136293) 67108864, degreeTerms% "01678 1;01681 -1;05381 -1;05802 -1;06599 -1;06979 -1;08452 -1;08528 -1;09325 -1;09475 -1;09988 -1;10185 -1;10663 -1;10898 -1;11250 -1;11475 -1;11601 -1;11756 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01681 P002.0806;05381 P002.0807;05802 P002.0784;06599 P002.0799;06979 P002.0785;08452 P002.0808;08528 P002.0788;09325 P002.0801;09475 P002.0789;09988 P002.0809;10185 P002.0792;10663 P002.0803;10898 P002.0793;11250 P002.0810;11475 P002.0796;11601 P002.0805;11756 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5632827) 67108864, degreeTerms% "01678 1;01679 -1;07196 -1;07391 -1;07685 -1;08048 -1;09988 -2;10185 -2;10663 -2;10898 -2;11250 -1;11475 -1;11601 -1;11756 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01679 P002.0776;07196 P002.0811;07391 P002.0790;07685 P002.0819;08048 P002.0791;09988 P002.0809;10185 P002.0792;10663 P002.0803;10898 P002.0793;09988 P002.0812;10185 P002.0794;10663 P002.0804;10898 P002.0795;11250 P002.0810;11475 P002.0796;11601 P002.0805;11756 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (5540173) 67108864, degreeTerms% "01694 1;01705 -1;04318 -1;04448 -1;07711 -1;08067 -1;07781 -2;08107 -2;11115 -2;11525 -2;11170 -1;11577 -1;11787 -1;11882 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01705 P002.0709;04318 P002.0836;04448 P002.0837;07711 P002.0838;08067 P002.0839;07781 P002.0840;08107 P002.0841;11115 P002.0842;11525 P002.0843;07781 P002.0844;08107 P002.0845;11115 P002.0846;11525 P002.0847;11170 P002.0848;11577 P002.0849;11787 P002.0850;11882 P002.0851"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2383593648022951432313555828675384707) 12144133315005644969679264602004652032, degreeTerms% "01694 1;01701 -1;04360 -1;04448 -1;07822 -1;08067 -1;07841 -2;08107 -2;11196 -2;11525 -2;11230 -1;11577 -1;11822 -1;11882 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01701 P002.0709;04360 P002.0852;04448 P002.0837;07822 P002.0853;08067 P002.0839;07841 P002.0854;08107 P002.0841;11196 P002.0855;11525 P002.0843;07841 P002.0856;08107 P002.0845;11196 P002.0857;11525 P002.0847;11230 P002.0858;11577 P002.0849;11822 P002.0859;11882 P002.0851"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (477086217214305265805032417989236551) 12144133315005644969679264602004652032, degreeTerms% "01694 1;01698 -1;07407 -1;07711 -1;07822 -1;08067 -1;10929 -2;11115 -2;11196 -2;11525 -2;11761 -1;11787 -1;11822 -1;11882 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01698 P002.0709;07407 P002.0860;07711 P002.0838;07822 P002.0853;08067 P002.0839;10929 P002.0861;11115 P002.0842;11196 P002.0855;11525 P002.0843;10929 P002.0862;11115 P002.0846;11196 P002.0857;11525 P002.0847;11761 P002.0863;11787 P002.0850;11822 P002.0859;11882 P002.0851"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-287937) 4194304, degreeTerms% "01694 1;01695 -1;07438 -1;07781 -1;07841 -1;08107 -1;10929 -1;11115 -1;11196 -1;11525 -1;10956 -1;11170 -1;11230 -1;11577 -1;11761 -1;11787 -1;11822 -1;11882 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01695 P002.0763;07438 P002.0864;07781 P002.0840;07841 P002.0854;08107 P002.0841;10929 P002.0861;11115 P002.0842;11196 P002.0855;11525 P002.0843;10956 P002.0865;11170 P002.0848;11230 P002.0858;11577 P002.0849;11761 P002.0863;11787 P002.0850;11822 P002.0859;11882 P002.0851"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00688
end
