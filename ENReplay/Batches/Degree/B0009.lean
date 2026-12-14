module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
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
namespace EN.Certificate.ReplayDegreeRows.Rows00576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (472365955617103316325981462164723) 5111167220120220946834707324076032, degreeTerms% "01388 1;01403 -1;04109 -1;04354 -1;05623 -1;06747 -1;05637 -1;06754 -1;08431 -1;09291 -1;07233 -1;07768 -1;09967 -1;10607 -1;09974 -1;10614 -1;11058 -1;11461 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01403 P002.0708;04109 P002.0711;04354 P002.0712;05623 P002.0713;06747 P002.0714;05637 P002.0715;06754 P002.0716;08431 P002.0717;09291 P002.0718;07233 P002.0719;07768 P002.0720;09967 P002.0721;10607 P002.0722;09974 P002.0723;10614 P002.0724;11058 P002.0725;11461 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2325997) 67108864, degreeTerms% "01388 1;01398 -1;04238 -1;04354 -1;06305 -1;06747 -1;06319 -1;06754 -1;09135 -1;09291 -1;07581 -1;07768 -1;10326 -1;10607 -1;10333 -1;10614 -1;11236 -1;11461 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01398 P002.0708;04238 P002.0760;04354 P002.0712;06305 P002.0728;06747 P002.0714;06319 P002.0729;06754 P002.0716;09135 P002.0730;09291 P002.0718;07581 P002.0731;07768 P002.0720;10326 P002.0732;10607 P002.0722;10333 P002.0748;10614 P002.0724;11236 P002.0734;11461 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (11133065) 67108864, degreeTerms% "01388 1;01394 -1;05030 -1;05623 -1;06305 -1;06747 -1;07462 -1;08431 -1;09135 -1;09291 -1;09770 -1;09967 -1;10326 -1;10607 -1;10967 -1;11058 -1;11236 -1;11461 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01394 P002.0708;05030 P002.0751;05623 P002.0713;06305 P002.0728;06747 P002.0714;07462 P002.0736;08431 P002.0717;09135 P002.0730;09291 P002.0718;09770 P002.0737;09967 P002.0721;10326 P002.0732;10607 P002.0722;10967 P002.0738;11058 P002.0725;11236 P002.0734;11461 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-10867) 8388608, degreeTerms% "01388 1;01391 -1;05055 -1;05637 -1;06319 -1;06754 -1;07462 -1;08431 -1;09135 -1;09291 -1;09774 -1;09974 -1;10333 -1;10614 -1;10967 -1;11058 -1;11236 -1;11461 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01391 P002.0708;05055 P002.0739;05637 P002.0715;06319 P002.0729;06754 P002.0716;07462 P002.0736;08431 P002.0717;09135 P002.0730;09291 P002.0718;09774 P002.0750;09974 P002.0723;10333 P002.0748;10614 P002.0724;10967 P002.0738;11058 P002.0725;11236 P002.0734;11461 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (647075037450928262293620771587111) 5111167220120220946834707324076032, degreeTerms% "01388 1;01389 -1;07024 -1;07233 -1;07581 -1;07768 -1;09770 -1;09967 -1;10326 -1;10607 -1;09774 -1;09974 -1;10333 -1;10614 -1;10967 -1;11058 -1;11236 -1;11461 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01389 P002.0708;07024 P002.0741;07233 P002.0719;07581 P002.0731;07768 P002.0720;09770 P002.0737;09967 P002.0721;10326 P002.0732;10607 P002.0722;09774 P002.0750;09974 P002.0723;10333 P002.0748;10614 P002.0724;10967 P002.0738;11058 P002.0725;11236 P002.0734;11461 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3682535) 33554432, degreeTerms% "00471 1;00472 -1;01424 -1;01701 -1;02630 -1;03099 -1;02779 -1;03225 -1;03221 -1;03604 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00472 P002.0695;01424 P002.0704;02630 P002.0705;02779 P002.0706;03221 P002.0761;01701 P002.0700;03099 P002.0701;03225 P002.0702;03604 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4408493) 67108864, degreeTerms% "00471 1;00475 -1;01282 -1;01701 -1;02555 -1;03099 -1;02626 -1;03225 -1;03090 -1;03604 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00475 P002.0695;01282 P002.0696;02555 P002.0697;02626 P002.0698;03090 P002.0699;01701 P002.0700;03099 P002.0701;03225 P002.0702;03604 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1049067) 33554432, degreeTerms% "00471 1;00482 -1;01275 -1;02630 -1;02555 -1;03099 -1;01695 -1;03221 -1;03090 -1;03604 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00482 P002.0762;01275 P002.0708;01695 P002.0763;02555 P002.0697;03090 P002.0699;02630 P002.0705;03221 P002.0761;03099 P002.0701;03604 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5251605) 67108864, degreeTerms% "00471 1;00480 -1;01412 -1;02779 -1;02626 -1;03225 -1;01695 -1;03221 -1;03090 -1;03604 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00480 P002.0695;01412 P002.0710;01695 P002.0763;02626 P002.0698;03090 P002.0699;02779 P002.0706;03221 P002.0761;03225 P002.0702;03604 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2669163) 16777216, degreeTerms% "01409 1;01424 -1;04116 -1;04360 -1;05644 -1;06766 -1;05679 -1;06793 -1;08465 -1;09345 -1;07275 -1;07841 -1;10030 -1;10705 -1;10044 -1;10719 -1;11065 -1;11468 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01424 P002.0708;04116 P002.0711;04360 P002.0712;05644 P002.0713;06766 P002.0714;05679 P002.0715;06793 P002.0716;08465 P002.0717;09345 P002.0718;07275 P002.0719;07841 P002.0720;10030 P002.0721;10705 P002.0722;10044 P002.0723;10719 P002.0724;11065 P002.0725;11468 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3146703222922955428327203983252528093) 12144133315005644969679264602004652032, degreeTerms% "01409 1;01419 -1;04209 -1;04360 -1;06333 -1;06766 -1;06382 -1;06793 -1;09154 -1;09345 -1;07594 -1;07841 -1;10373 -1;10705 -1;10399 -1;10719 -1;11243 -1;11468 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01419 P002.0708;04209 P002.0760;04360 P002.0712;06333 P002.0728;06766 P002.0714;06382 P002.0729;06793 P002.0716;09154 P002.0730;09345 P002.0718;07594 P002.0764;07841 P002.0720;10373 P002.0732;10705 P002.0722;10399 P002.0748;10719 P002.0724;11243 P002.0734;11468 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1580023) 67108864, degreeTerms% "01409 1;01415 -1;05012 -1;05644 -1;06333 -1;06766 -1;07438 -1;08465 -1;09154 -1;09345 -1;09758 -1;10030 -1;10373 -1;10705 -1;10956 -1;11065 -1;11243 -1;11468 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01415 P002.0708;05012 P002.0751;05644 P002.0713;06333 P002.0728;06766 P002.0714;07438 P002.0736;08465 P002.0717;09154 P002.0730;09345 P002.0718;09758 P002.0737;10030 P002.0721;10373 P002.0732;10705 P002.0722;10956 P002.0738;11065 P002.0725;11243 P002.0734;11468 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (730809) 67108864, degreeTerms% "01409 1;01412 -1;05062 -1;05679 -1;06382 -1;06793 -1;07438 -1;08465 -1;09154 -1;09345 -1;09792 -1;10044 -1;10399 -1;10719 -1;10956 -1;11065 -1;11243 -1;11468 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01412 P002.0708;05062 P002.0739;05679 P002.0715;06382 P002.0729;06793 P002.0716;07438 P002.0736;08465 P002.0717;09154 P002.0730;09345 P002.0718;09792 P002.0765;10044 P002.0723;10399 P002.0748;10719 P002.0724;10956 P002.0738;11065 P002.0725;11243 P002.0734;11468 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1573005432225819312307446764960306527) 6072066657502822484839632301002326016, degreeTerms% "01409 1;01410 -1;07071 -1;07275 -1;07594 -1;07841 -1;09758 -1;10030 -1;10373 -1;10705 -1;09792 -1;10044 -1;10399 -1;10719 -1;10956 -1;11065 -1;11243 -1;11468 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01410 P002.0708;07071 P002.0741;07275 P002.0719;07594 P002.0764;07841 P002.0720;09758 P002.0737;10030 P002.0721;10373 P002.0732;10705 P002.0722;09792 P002.0765;10044 P002.0723;10399 P002.0748;10719 P002.0724;10956 P002.0738;11065 P002.0725;11243 P002.0734;11468 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4540003) 33554432, degreeTerms% "00495 1;00499 -1;01441 -1;01717 -1;02706 -2;03136 -2;03237 -1;03620 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00499 P002.0695;01441 P002.0710;01717 P002.0709;02706 P002.0698;03136 P002.0699;02706 P002.0742;03136 P002.0707;03237 P002.0766;03620 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-13153723) 67108864, degreeTerms% "00495 1;00506 -1;01300 -1;01717 -1;02571 -2;03136 -2;03148 -1;03620 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00506 P002.0695;01300 P002.0708;01717 P002.0709;02571 P002.0697;03136 P002.0699;02571 P002.0705;03136 P002.0707;03148 P002.0701;03620 P002.0703"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5142437) 67108864, degreeTerms% "00495 1;00496 -1;01333 -1;02706 -1;02571 -1;03136 -1;01727 -1;03237 -1;03148 -1;03620 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00496 P002.0743;01333 P002.0696;02571 P002.0697;02706 P002.0698;03136 P002.0699;01727 P002.0767;03148 P002.0701;03237 P002.0766;03620 P002.0703"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5142437) 67108864, degreeTerms% "00495 1;00496 -1;01333 -1;02706 -1;02571 -1;03136 -1;01727 -1;03237 -1;03148 -1;03620 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00496 P002.0743;01333 P002.0696;02571 P002.0697;02706 P002.0698;03136 P002.0699;01727 P002.0767;03148 P002.0701;03237 P002.0766;03620 P002.0703"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2521768715301742664206356692915475193) 6928187166872959493434445777785061376, degreeTerms% "01430 1;01441 -1;04122 -1;04366 -1;05658 -2;06779 -2;08472 -1;09352 -1;07281 -1;07848 -1;10037 -2;10712 -2;11071 -1;11475 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01441 P002.0708;04122 P002.0711;04366 P002.0712;05658 P002.0713;06779 P002.0714;05658 P002.0715;06779 P002.0716;08472 P002.0717;09352 P002.0718;07281 P002.0719;07848 P002.0720;10037 P002.0721;10712 P002.0722;10037 P002.0723;10712 P002.0724;11071 P002.0725;11475 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3622995) 16777216, degreeTerms% "01430 1;01437 -1;04216 -1;04366 -1;06347 -2;06779 -2;09161 -1;09352 -1;07601 -1;07848 -1;10380 -2;10712 -2;11250 -1;11475 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01437 P002.0708;04216 P002.0760;04366 P002.0712;06347 P002.0728;06779 P002.0714;06347 P002.0729;06779 P002.0716;09161 P002.0730;09352 P002.0718;07601 P002.0764;07848 P002.0720;10380 P002.0732;10712 P002.0722;10380 P002.0748;10712 P002.0724;11250 P002.0734;11475 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (70314736435862629273580109146397209) 2309395722290986497811481925928353792, degreeTerms% "01430 1;01433 -1;05037 -1;05658 -1;06347 -1;06779 -1;07451 -1;08472 -1;09161 -1;09352 -1;09785 -1;10037 -1;10380 -1;10712 -1;10962 -1;11071 -1;11250 -1;11475 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01433 P002.0745;05037 P002.0751;05658 P002.0713;06347 P002.0728;06779 P002.0714;07451 P002.0736;08472 P002.0717;09161 P002.0730;09352 P002.0718;09785 P002.0737;10037 P002.0721;10380 P002.0732;10712 P002.0722;10962 P002.0738;11071 P002.0725;11250 P002.0734;11475 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1021639) 33554432, degreeTerms% "01430 1;01433 -1;05037 -1;05658 -1;06347 -1;06779 -1;07451 -1;08472 -1;09161 -1;09352 -1;09785 -1;10037 -1;10380 -1;10712 -1;10962 -1;11071 -1;11250 -1;11475 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01433 P002.0745;05037 P002.0751;05658 P002.0713;06347 P002.0728;06779 P002.0714;07451 P002.0736;08472 P002.0717;09161 P002.0730;09352 P002.0718;09785 P002.0737;10037 P002.0721;10380 P002.0732;10712 P002.0722;10962 P002.0738;11071 P002.0725;11250 P002.0734;11475 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2791589) 33554432, degreeTerms% "01430 1;01431 -1;07078 -1;07281 -1;07601 -1;07848 -1;09785 -2;10037 -2;10380 -2;10712 -2;10962 -1;11071 -1;11250 -1;11475 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01431 P002.0708;07078 P002.0741;07281 P002.0719;07601 P002.0764;07848 P002.0720;09785 P002.0737;10037 P002.0721;10380 P002.0732;10712 P002.0722;09785 P002.0759;10037 P002.0723;10380 P002.0748;10712 P002.0724;10962 P002.0738;11071 P002.0725;11250 P002.0734;11475 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1580591) 33554432, degreeTerms% "00530 1;00534 -1;01457 -1;01755 -1;02800 -2;03281 -2;03531 -1;03648 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00534 P001.0478;01457 P002.0768;01755 P002.0769;02800 P002.0770;03281 P002.0771;02800 P002.0772;03281 P002.0773;03531 P002.0774;03648 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-39705) 2097152, degreeTerms% "00530 1;00537 -1;01453 -1;01755 -1;02795 -2;03281 -2;03527 -1;03648 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00537 P001.0478;01453 P002.0776;01755 P002.0769;02795 P002.0777;03281 P002.0771;02795 P002.0778;03281 P002.0773;03527 P002.0779;03648 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-141481) 8388608, degreeTerms% "00530 1;00531 -1;02208 -1;02800 -1;02795 -1;03281 -1;03265 -1;03531 -1;03527 -1;03648 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00531 P001.0604;02208 P002.0780;02795 P002.0777;02800 P002.0770;03281 P002.0771;03265 P002.0781;03527 P002.0779;03531 P002.0774;03648 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-141481) 8388608, degreeTerms% "00530 1;00531 -1;02208 -1;02800 -1;02795 -1;03281 -1;03265 -1;03531 -1;03527 -1;03648 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00531 P001.0604;02208 P002.0780;02795 P002.0777;02800 P002.0770;03281 P002.0771;03265 P002.0781;03527 P002.0779;03531 P002.0774;03648 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1124709) 33554432, degreeTerms% "01446 1;01457 -1;04127 -1;04372 -1;05686 -2;06811 -2;08478 -1;09358 -1;07297 -1;07867 -1;10051 -2;10726 -2;11301 -1;11636 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01457 P002.0776;04127 P002.0782;04372 P002.0783;05686 P002.0784;06811 P002.0785;05686 P002.0786;06811 P002.0787;08478 P002.0788;09358 P002.0789;07297 P002.0790;07867 P002.0791;10051 P002.0792;10726 P002.0793;10051 P002.0794;10726 P002.0795;11301 P002.0796;11636 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (120717) 16777216, degreeTerms% "01446 1;01453 -1;04255 -1;04372 -1;06403 -2;06811 -2;09178 -1;09358 -1;07627 -1;07867 -1;10411 -2;10726 -2;11481 -1;11636 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01453 P002.0776;04255 P002.0798;04372 P002.0783;06403 P002.0799;06811 P002.0785;06403 P002.0800;06811 P002.0787;09178 P002.0801;09358 P002.0789;07627 P002.0802;07867 P002.0791;10411 P002.0803;10726 P002.0793;10411 P002.0804;10726 P002.0795;11481 P002.0805;11636 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (25287) 33554432, degreeTerms% "01446 1;01449 -1;05262 -1;05686 -1;06403 -1;06811 -1;08392 -1;08478 -1;09178 -1;09358 -1;09799 -1;10051 -1;10411 -1;10726 -1;11076 -1;11301 -1;11481 -1;11636 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01449 P002.0806;05262 P002.0807;05686 P002.0784;06403 P002.0799;06811 P002.0785;08392 P002.0808;08478 P002.0788;09178 P002.0801;09358 P002.0789;09799 P002.0809;10051 P002.0792;10411 P002.0803;10726 P002.0793;11076 P002.0810;11301 P002.0796;11481 P002.0805;11636 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (25287) 33554432, degreeTerms% "01446 1;01449 -1;05262 -1;05686 -1;06403 -1;06811 -1;08392 -1;08478 -1;09178 -1;09358 -1;09799 -1;10051 -1;10411 -1;10726 -1;11076 -1;11301 -1;11481 -1;11636 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01449 P002.0806;05262 P002.0807;05686 P002.0784;06403 P002.0799;06811 P002.0785;08392 P002.0808;08478 P002.0788;09178 P002.0801;09358 P002.0789;09799 P002.0809;10051 P002.0792;10411 P002.0803;10726 P002.0793;11076 P002.0810;11301 P002.0796;11481 P002.0805;11636 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2835059) 67108864, degreeTerms% "01446 1;01447 -1;07097 -1;07297 -1;07627 -1;07867 -1;09799 -2;10051 -2;10411 -2;10726 -2;11076 -1;11301 -1;11481 -1;11636 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01447 P002.0776;07097 P002.0811;07297 P002.0790;07627 P002.0802;07867 P002.0791;09799 P002.0809;10051 P002.0792;10411 P002.0803;10726 P002.0793;09799 P002.0812;10051 P002.0794;10411 P002.0804;10726 P002.0795;11076 P002.0810;11301 P002.0796;11481 P002.0805;11636 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1272653) 33554432, degreeTerms% "00560 1;00570 -1;01477 -1;01770 -1;02815 -1;03301 -1;02855 -1;03318 -1;03557 -1;03680 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00570 P001.0478;01477 P002.0776;01770 P002.0769;02815 P002.0777;03301 P002.0771;02855 P002.0778;03318 P002.0773;03557 P002.0813;03680 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-350537) 8388608, degreeTerms% "00560 1;00566 -1;01509 -1;01770 -1;02871 -1;03301 -1;02892 -1;03318 -1;03571 -1;03680 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00566 P001.0478;01509 P002.0768;01770 P002.0769;02871 P002.0770;03301 P002.0771;02892 P002.0772;03318 P002.0773;03571 P002.0774;03680 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2257261) 67108864, degreeTerms% "00560 1;00563 -1;02096 -1;02815 -1;02871 -1;03301 -1;03203 -1;03557 -1;03571 -1;03680 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00563 P001.0478;02096 P002.0780;02815 P002.0777;02871 P002.0770;03301 P002.0771;03203 P002.0781;03557 P002.0813;03571 P002.0774;03680 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4796641) 67108864, degreeTerms% "00560 1;00561 -1;02228 -1;02855 -1;02892 -1;03318 -1;03203 -1;03557 -1;03571 -1;03680 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00561 P001.0478;02228 P002.0814;02855 P002.0778;02892 P002.0772;03318 P002.0773;03203 P002.0781;03557 P002.0813;03571 P002.0774;03680 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6333107) 33554432, degreeTerms% "01462 1;01477 -1;04132 -1;04377 -1;05693 -1;06817 -1;05705 -1;06824 -1;08489 -1;09369 -1;07308 -1;07885 -1;10063 -1;10738 -1;10077 -1;10752 -1;11307 -1;11642 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01477 P002.0776;04132 P002.0782;04377 P002.0783;05693 P002.0784;06817 P002.0785;05705 P002.0786;06824 P002.0787;08489 P002.0815;09369 P002.0789;07308 P002.0790;07885 P002.0791;10063 P002.0792;10738 P002.0793;10077 P002.0794;10752 P002.0795;11307 P002.0796;11642 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1282001) 67108864, degreeTerms% "01462 1;01472 -1;04259 -1;04377 -1;06410 -1;06817 -1;06417 -1;06824 -1;09184 -1;09369 -1;07637 -1;07885 -1;10418 -1;10738 -1;10432 -1;10752 -1;11487 -1;11642 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01472 P002.0776;04259 P002.0798;04377 P002.0783;06410 P002.0799;06817 P002.0785;06417 P002.0800;06824 P002.0787;09184 P002.0801;09369 P002.0789;07637 P002.0802;07885 P002.0791;10418 P002.0803;10738 P002.0793;10432 P002.0804;10752 P002.0795;11487 P002.0805;11642 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6452775) 67108864, degreeTerms% "01462 1;01468 -1;05220 -1;05693 -1;06410 -1;06817 -1;08350 -1;08489 -1;09184 -1;09369 -1;09806 -1;10063 -1;10418 -1;10738 -1;11082 -1;11307 -1;11487 -1;11642 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01468 P002.0776;05220 P002.0807;05693 P002.0784;06410 P002.0799;06817 P002.0785;08350 P002.0808;08489 P002.0815;09184 P002.0801;09369 P002.0789;09806 P002.0809;10063 P002.0792;10418 P002.0803;10738 P002.0793;11082 P002.0810;11307 P002.0796;11487 P002.0805;11642 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1393289) 16777216, degreeTerms% "01462 1;01465 -1;05269 -1;05705 -1;06417 -1;06824 -1;08350 -1;08489 -1;09184 -1;09369 -1;09820 -1;10077 -1;10432 -1;10752 -1;11082 -1;11307 -1;11487 -1;11642 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01465 P002.0776;05269 P002.0816;05705 P002.0786;06417 P002.0800;06824 P002.0787;08350 P002.0808;08489 P002.0815;09184 P002.0801;09369 P002.0789;09820 P002.0812;10077 P002.0794;10432 P002.0804;10752 P002.0795;11082 P002.0810;11307 P002.0796;11487 P002.0805;11642 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6371787) 67108864, degreeTerms% "01462 1;01463 -1;07109 -1;07308 -1;07637 -1;07885 -1;09806 -1;10063 -1;10418 -1;10738 -1;09820 -1;10077 -1;10432 -1;10752 -1;11082 -1;11307 -1;11487 -1;11642 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01463 P002.0776;07109 P002.0811;07308 P002.0790;07637 P002.0802;07885 P002.0791;09806 P002.0809;10063 P002.0792;10418 P002.0803;10738 P002.0793;09820 P002.0812;10077 P002.0794;10432 P002.0804;10752 P002.0795;11082 P002.0810;11307 P002.0796;11487 P002.0805;11642 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1231077) 33554432, degreeTerms% "01483 1;01494 -1;04138 -1;04383 -1;05712 -2;06830 -2;08494 -1;09376 -1;07302 -1;07879 -1;10070 -2;10745 -2;11314 -1;11649 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01494 P002.0776;04138 P002.0782;04383 P002.0783;05712 P002.0784;06830 P002.0785;05712 P002.0786;06830 P002.0787;08494 P002.0788;09376 P002.0789;07302 P002.0790;07879 P002.0791;10070 P002.0792;10745 P002.0793;10070 P002.0794;10745 P002.0795;11314 P002.0796;11649 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-337801) 67108864, degreeTerms% "01483 1;01490 -1;04266 -1;04383 -1;06424 -2;06830 -2;09191 -1;09376 -1;07631 -1;07879 -1;10425 -2;10745 -2;11494 -1;11649 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01490 P002.0776;04266 P002.0798;04383 P002.0783;06424 P002.0799;06830 P002.0785;06424 P002.0800;06830 P002.0787;09191 P002.0801;09376 P002.0789;07631 P002.0802;07879 P002.0791;10425 P002.0803;10745 P002.0793;10425 P002.0804;10745 P002.0795;11494 P002.0805;11649 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-524919) 67108864, degreeTerms% "01483 1;01486 -1;05276 -1;05712 -1;06424 -1;06830 -1;08398 -1;08494 -1;09191 -1;09376 -1;09813 -1;10070 -1;10425 -1;10745 -1;11089 -1;11314 -1;11494 -1;11649 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01486 P002.0806;05276 P002.0807;05712 P002.0784;06424 P002.0799;06830 P002.0785;08398 P002.0808;08494 P002.0788;09191 P002.0801;09376 P002.0789;09813 P002.0809;10070 P002.0792;10425 P002.0803;10745 P002.0793;11089 P002.0810;11314 P002.0796;11494 P002.0805;11649 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-524919) 67108864, degreeTerms% "01483 1;01486 -1;05276 -1;05712 -1;06424 -1;06830 -1;08398 -1;08494 -1;09191 -1;09376 -1;09813 -1;10070 -1;10425 -1;10745 -1;11089 -1;11314 -1;11494 -1;11649 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01486 P002.0806;05276 P002.0807;05712 P002.0784;06424 P002.0799;06830 P002.0785;08398 P002.0808;08494 P002.0788;09191 P002.0801;09376 P002.0789;09813 P002.0809;10070 P002.0792;10425 P002.0803;10745 P002.0793;11089 P002.0810;11314 P002.0796;11494 P002.0805;11649 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (121381) 8388608, degreeTerms% "01483 1;01484 -1;07103 -1;07302 -1;07631 -1;07879 -1;09813 -2;10070 -2;10425 -2;10745 -2;11089 -1;11314 -1;11494 -1;11649 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01484 P002.0776;07103 P002.0811;07302 P002.0790;07631 P002.0802;07879 P002.0791;09813 P002.0809;10070 P002.0792;10425 P002.0803;10745 P002.0793;09813 P002.0812;10070 P002.0794;10425 P002.0804;10745 P002.0795;11089 P002.0810;11314 P002.0796;11494 P002.0805;11649 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2374691) 67108864, degreeTerms% "00550 1;00556 -1;01514 -1;01766 -1;02876 -1;03296 -1;02897 -1;03314 -1;03576 -1;03675 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00556 P001.0478;01514 P002.0768;01766 P002.0769;02876 P002.0770;03296 P002.0771;02897 P002.0772;03314 P002.0773;03576 P002.0774;03675 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-452873) 16777216, degreeTerms% "00550 1;00566 -1;01472 -1;01766 -1;02810 -1;03296 -1;02850 -1;03314 -1;03551 -1;03675 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00566 P001.0478;01472 P002.0776;01766 P002.0769;02810 P002.0817;03296 P002.0771;02850 P002.0778;03314 P002.0773;03551 P002.0813;03675 P002.0775"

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

end EN.Certificate.ReplayDegreeRows.Rows00608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2786615) 67108864, degreeTerms% "00550 1;00553 -1;02092 -1;02876 -1;02810 -1;03296 -1;03200 -1;03576 -1;03551 -1;03675 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00553 P001.0478;02092 P002.0780;02810 P002.0817;02876 P002.0770;03296 P002.0771;03200 P002.0781;03551 P002.0813;03576 P002.0774;03675 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1923447) 33554432, degreeTerms% "00550 1;00551 -1;02224 -1;02897 -1;02850 -1;03314 -1;03200 -1;03576 -1;03551 -1;03675 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00551 P001.0478;02224 P002.0814;02850 P002.0778;02897 P002.0772;03314 P002.0773;03200 P002.0781;03551 P002.0813;03576 P002.0774;03675 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-362501) 33554432, degreeTerms% "01499 1;01514 -1;04144 -1;04388 -1;05719 -1;06836 -1;05726 -1;06843 -1;08500 -1;09388 -1;07314 -1;07898 -1;10084 -1;10766 -1;10091 -1;10773 -1;11333 -1;11673 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01514 P002.0776;04144 P002.0782;04388 P002.0783;05719 P002.0784;06836 P002.0785;05726 P002.0786;06843 P002.0787;08500 P002.0788;09388 P002.0789;07314 P002.0790;07898 P002.0791;10084 P002.0792;10766 P002.0793;10091 P002.0794;10773 P002.0795;11333 P002.0796;11673 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (581241) 16777216, degreeTerms% "01499 1;01509 -1;04259 -1;04388 -1;06431 -1;06836 -1;06445 -1;06843 -1;09203 -1;09388 -1;07637 -1;07898 -1;10446 -1;10766 -1;10453 -1;10773 -1;11518 -1;11673 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01509 P002.0776;04259 P002.0818;04388 P002.0783;06431 P002.0799;06836 P002.0785;06445 P002.0800;06843 P002.0787;09203 P002.0801;09388 P002.0789;07637 P002.0819;07898 P002.0791;10446 P002.0803;10766 P002.0793;10453 P002.0804;10773 P002.0795;11518 P002.0805;11673 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1375939) 67108864, degreeTerms% "01499 1;01505 -1;05283 -1;05719 -1;06431 -1;06836 -1;08404 -1;08500 -1;09203 -1;09388 -1;09827 -1;10084 -1;10446 -1;10766 -1;11108 -1;11333 -1;11518 -1;11673 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01505 P002.0776;05283 P002.0807;05719 P002.0784;06431 P002.0799;06836 P002.0785;08404 P002.0808;08500 P002.0788;09203 P002.0801;09388 P002.0789;09827 P002.0809;10084 P002.0792;10446 P002.0803;10766 P002.0793;11108 P002.0810;11333 P002.0796;11518 P002.0805;11673 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1094193) 67108864, degreeTerms% "01499 1;01502 -1;05297 -1;05726 -1;06445 -1;06843 -1;08404 -1;08500 -1;09203 -1;09388 -1;09834 -1;10091 -1;10453 -1;10773 -1;11108 -1;11333 -1;11518 -1;11673 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01502 P002.0776;05297 P002.0816;05726 P002.0786;06445 P002.0800;06843 P002.0787;08404 P002.0808;08500 P002.0788;09203 P002.0801;09388 P002.0789;09834 P002.0812;10091 P002.0794;10453 P002.0804;10773 P002.0795;11108 P002.0810;11333 P002.0796;11518 P002.0805;11673 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-872617) 67108864, degreeTerms% "01499 1;01500 -1;07116 -1;07314 -1;07637 -1;07898 -1;09827 -1;10084 -1;10446 -1;10766 -1;09834 -1;10091 -1;10453 -1;10773 -1;11108 -1;11333 -1;11518 -1;11673 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01500 P002.0776;07116 P002.0811;07314 P002.0790;07637 P002.0819;07898 P002.0791;09827 P002.0809;10084 P002.0792;10446 P002.0803;10766 P002.0793;09834 P002.0812;10091 P002.0794;10453 P002.0804;10773 P002.0795;11108 P002.0810;11333 P002.0796;11518 P002.0805;11673 P002.0797"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3054623) 67108864, degreeTerms% "00595 1;00605 -1;01535 -1;01786 -1;02800 -1;03350 -1;02939 -1;03475 -1;03531 -1;03713 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00605 P001.0478;01535 P002.0776;01786 P002.0769;02800 P002.0817;03350 P002.0771;02939 P002.0820;03475 P002.0773;03531 P002.0813;03713 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1475069) 67108864, degreeTerms% "00595 1;00601 -1;01667 -1;01786 -1;03025 -1;03350 -1;03065 -1;03475 -1;03606 -1;03713 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00601 P001.0478;01667 P002.0768;01786 P002.0769;03025 P002.0821;03350 P002.0771;03065 P002.0772;03475 P002.0773;03606 P002.0822;03713 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1248037) 33554432, degreeTerms% "00595 1;00598 -1;02038 -1;02800 -1;03025 -1;03350 -1;03095 -1;03531 -1;03606 -1;03713 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00598 P001.0478;02038 P002.0780;02800 P002.0817;03025 P002.0821;03350 P002.0771;03095 P002.0781;03531 P002.0813;03606 P002.0822;03713 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-395851) 16777216, degreeTerms% "00595 1;00596 -1;02249 -1;02939 -1;03065 -1;03475 -1;03095 -1;03531 -1;03606 -1;03713 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00596 P001.0478;02249 P002.0814;02939 P002.0820;03065 P002.0772;03475 P002.0773;03095 P002.0781;03531 P002.0813;03606 P002.0822;03713 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (130549) 67108864, degreeTerms% "01520 1;01535 -1;04150 -1;04394 -1;05686 -1;06855 -1;05740 -1;06910 -1;08478 -1;09402 -1;07356 -1;07981 -1;10112 -1;10794 -1;10138 -1;10825 -1;11340 -1;11680 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01535 P002.0776;04150 P002.0782;04394 P002.0783;05686 P002.0823;06855 P002.0785;05740 P002.0824;06910 P002.0787;08478 P002.0815;09402 P002.0789;07356 P002.0790;07981 P002.0791;10112 P002.0792;10794 P002.0793;10138 P002.0825;10825 P002.0826;11340 P002.0796;11680 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1196371) 67108864, degreeTerms% "01520 1;01530 -1;04272 -1;04394 -1;06459 -1;06855 -1;06508 -1;06910 -1;09217 -1;09402 -1;07678 -1;07981 -1;10474 -1;10794 -1;10579 -1;10825 -1;11525 -1;11680 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01530 P002.0776;04272 P002.0798;04394 P002.0783;06459 P002.0799;06855 P002.0785;06508 P002.0800;06910 P002.0787;09217 P002.0801;09402 P002.0789;07678 P002.0802;07981 P002.0791;10474 P002.0803;10794 P002.0793;10579 P002.0804;10825 P002.0826;11525 P002.0805;11680 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1333219) 33554432, degreeTerms% "01520 1;01526 -1;05213 -1;05686 -1;06459 -1;06855 -1;08337 -1;08478 -1;09217 -1;09402 -1;09855 -1;10112 -1;10474 -1;10794 -1;11115 -1;11340 -1;11525 -1;11680 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01526 P002.0776;05213 P002.0807;05686 P002.0823;06459 P002.0799;06855 P002.0785;08337 P002.0808;08478 P002.0815;09217 P002.0801;09402 P002.0789;09855 P002.0809;10112 P002.0792;10474 P002.0803;10794 P002.0793;11115 P002.0810;11340 P002.0796;11525 P002.0805;11680 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3330687) 67108864, degreeTerms% "01520 1;01523 -1;05304 -1;05740 -1;06508 -1;06910 -1;08337 -1;08478 -1;09217 -1;09402 -1;09946 -1;10138 -1;10579 -1;10825 -1;11115 -1;11340 -1;11525 -1;11680 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01523 P002.0776;05304 P002.0816;05740 P002.0824;06508 P002.0800;06910 P002.0787;08337 P002.0808;08478 P002.0815;09217 P002.0801;09402 P002.0789;09946 P002.0812;10138 P002.0825;10579 P002.0804;10825 P002.0826;11115 P002.0810;11340 P002.0796;11525 P002.0805;11680 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4905355) 67108864, degreeTerms% "01520 1;01521 -1;07155 -1;07356 -1;07678 -1;07981 -1;09855 -1;10112 -1;10474 -1;10794 -1;09946 -1;10138 -1;10579 -1;10825 -1;11115 -1;11340 -1;11525 -1;11680 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01521 P002.0776;07155 P002.0811;07356 P002.0790;07678 P002.0802;07981 P002.0791;09855 P002.0809;10112 P002.0792;10474 P002.0803;10794 P002.0793;09946 P002.0812;10138 P002.0825;10579 P002.0804;10825 P002.0826;11115 P002.0810;11340 P002.0796;11525 P002.0805;11680 P002.0797"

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

end EN.Certificate.ReplayDegreeRows.Rows00624
end
