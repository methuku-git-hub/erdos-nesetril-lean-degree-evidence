module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-882669) 67108864, degreeTerms% "04986 1;04989 -1;16259 -1;16911 -1;17028 -1;18466 -2;18016 -1;21923 -1;22546 -1;18214 -1;22171 -2;19047 -1;22744 -2;25639 -1;25782 -2;26024 -1;26596 -2;22043 -1;24705 -1;22671 -1;26541 -1;27417 -1;27443 -1;27509 -1;27609 -2;27554 -1;27689 -1;27725 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04989 R002.0763;16259 R002.0696;16911 R002.0697;17028 R002.0698;18466 R002.0699;18016 R002.0700;18466 R002.0701;21923 R002.0702;22546 R002.0703;18214 R002.0770;22171 R002.0705;19047 R002.0706;22744 R002.0707;25639 R002.0708;25782 R002.0709;26024 R002.0710;26596 R002.0711;22043 R002.0712;22171 R002.0713;24705 R002.0714;25782 R002.0715;22671 R002.0716;22744 R002.0717;26541 R002.0718;26596 R002.0719;27417 R002.0720;27443 R002.0721;27509 R002.0722;27609 R002.0723;27554 R002.0724;27609 R002.0725;27689 R002.0726;27725 R002.0727"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-882669) 67108864, degreeTerms% "04986 1;04989 -1;16259 -1;16911 -1;18016 -1;18466 -2;17028 -1;21923 -1;22546 -1;22043 -1;22171 -2;22671 -1;22744 -2;24705 -1;25782 -2;26541 -1;26596 -2;18214 -1;25639 -1;19047 -1;26024 -1;27417 -1;27443 -1;27554 -1;27609 -2;27509 -1;27689 -1;27725 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04989 R002.0763;16259 R002.0696;16911 R002.0697;17028 R002.0698;18466 R002.0699;18016 R002.0700;18466 R002.0701;21923 R002.0702;22546 R002.0703;18214 R002.0770;22171 R002.0705;19047 R002.0706;22744 R002.0707;25639 R002.0708;25782 R002.0709;26024 R002.0710;26596 R002.0711;22043 R002.0712;22171 R002.0713;24705 R002.0714;25782 R002.0715;22671 R002.0716;22744 R002.0717;26541 R002.0718;26596 R002.0719;27417 R002.0720;27443 R002.0721;27509 R002.0722;27609 R002.0723;27554 R002.0724;27609 R002.0725;27689 R002.0726;27725 R002.0727"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (276083) 16777216, degreeTerms% "04986 1;04988 -1;16679 -1;17028 -1;18016 -1;18466 -1;21797 -1;21923 -2;22546 -1;18934 -1;19047 -1;22671 -1;22744 -1;25978 -2;26024 -2;26541 -2;26596 -2;24467 -1;24705 -1;25639 -1;25782 -1;27456 -1;27509 -1;27554 -1;27609 -1;27634 -1;27689 -2;27725 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04988 R002.0763;16679 R002.0744;17028 R002.0698;18016 R002.0729;18466 R002.0699;21797 R002.0745;21923 R002.0702;21923 R002.0731;22546 R002.0703;18934 R002.0746;19047 R002.0706;22671 R002.0733;22744 R002.0707;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;24467 R002.0767;24705 R002.0714;25639 R002.0759;25782 R002.0715;25978 R002.0749;26541 R002.0718;26024 R002.0739;26596 R002.0719;27456 R002.0764;27509 R002.0722;27554 R002.0741;27609 R002.0723;27634 R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (276083) 16777216, degreeTerms% "04986 1;04988 -1;16679 -1;18016 -1;17028 -1;18466 -1;21797 -1;21923 -2;22546 -1;24467 -1;25639 -1;24705 -1;25782 -1;25978 -2;26024 -2;26541 -2;26596 -2;18934 -1;22671 -1;19047 -1;22744 -1;27456 -1;27554 -1;27509 -1;27609 -1;27634 -1;27689 -2;27725 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04988 R002.0763;16679 R002.0744;17028 R002.0698;18016 R002.0729;18466 R002.0699;21797 R002.0745;21923 R002.0702;21923 R002.0731;22546 R002.0703;18934 R002.0746;19047 R002.0706;22671 R002.0733;22744 R002.0707;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;24467 R002.0767;24705 R002.0714;25639 R002.0759;25782 R002.0715;25978 R002.0749;26541 R002.0718;26024 R002.0739;26596 R002.0719;27456 R002.0764;27509 R002.0722;27554 R002.0741;27609 R002.0723;27634 R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-120701) 67108864, degreeTerms% "04986 1;04987 -1;17973 -1;18214 -1;22043 -1;22171 -1;18934 -1;19047 -1;22671 -1;22744 -1;24467 -1;25639 -1;24705 -1;25782 -1;25978 -1;26024 -1;26541 -1;26596 -1;27394 -1;27417 -2;27443 -1;27456 -2;27509 -2;27554 -2;27609 -2;27634 -1;27689 -2;27725 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04987 R002.0763;17973 R002.0774;18214 R002.0770;22043 R002.0732;22171 R002.0705;18934 R002.0746;19047 R002.0706;22671 R002.0733;22744 R002.0707;24467 R002.0768;25639 R002.0708;24705 R002.0734;25782 R002.0709;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;27394 R002.0776;27417 R002.0720;27417 R002.0740;27443 R002.0721;27456 R002.0764;27509 R002.0722;27554 R002.0741;27609 R002.0723;27456 R002.0755;27554 R002.0724;27509 R002.0742;27609 R002.0725;27634 R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-120701) 67108864, degreeTerms% "04986 1;04987 -1;17973 -1;22043 -1;18214 -1;22171 -1;24467 -1;24705 -1;25639 -1;25782 -1;18934 -1;22671 -1;19047 -1;22744 -1;25978 -1;26541 -1;26024 -1;26596 -1;27394 -1;27417 -2;27443 -1;27456 -2;27509 -2;27554 -2;27609 -2;27634 -1;27689 -2;27725 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04987 R002.0763;17973 R002.0774;18214 R002.0770;22043 R002.0732;22171 R002.0705;18934 R002.0746;19047 R002.0706;22671 R002.0733;22744 R002.0707;24467 R002.0768;25639 R002.0708;24705 R002.0734;25782 R002.0709;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;27394 R002.0776;27417 R002.0720;27417 R002.0740;27443 R002.0721;27456 R002.0764;27509 R002.0722;27554 R002.0741;27609 R002.0723;27456 R002.0755;27554 R002.0724;27509 R002.0742;27609 R002.0725;27634 R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-612589) 33554432, degreeTerms% "00486 1;00488 -1;01290 -1;02564 -1;01707 -1;03107 -2;02637 -1;03230 -1;03611 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00488 P002.0762;01290 P002.0708;01707 P002.0709;02564 P002.0697;03107 P002.0699;02637 P002.0705;03230 P002.0707;03107 P002.0701;03611 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-612589) 33554432, degreeTerms% "00486 1;00488 -1;01290 -1;02564 -1;02637 -1;03107 -2;01707 -1;03230 -1;03611 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00488 P002.0762;01290 P002.0708;01707 P002.0709;02564 P002.0697;03107 P002.0699;02637 P002.0705;03230 P002.0707;03107 P002.0701;03611 P002.0703"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5721189) 67108864, degreeTerms% "00486 1;00487 -1;01422 -1;01707 -1;02637 -1;03107 -1;02778 -1;03230 -2;03611 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00487 P002.0762;01422 P002.0710;01707 P002.0709;02637 P002.0698;03107 P002.0699;02778 P002.0706;03230 P002.0707;03230 P002.0702;03611 P002.0703"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5721189) 67108864, degreeTerms% "00486 1;00487 -1;01422 -1;02637 -1;01707 -1;03107 -1;02778 -1;03230 -2;03611 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00487 P002.0762;01422 P002.0710;01707 P002.0709;02637 P002.0698;03107 P002.0699;02778 P002.0706;03230 P002.0707;03230 P002.0702;03611 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (18385) 8388608, degreeTerms% "01278 1;01281 -1;04993 -1;05495 -1;07412 -1;08342 -1;06211 -1;06659 -1;09091 -1;09220 -1;09746 -1;09858 -1;10932 -1;10998 -1;10278 -1;10477 -1;11199 -1;11424 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01281 P002.0708;04993 P002.0735;05495 P002.0713;06211 P002.0728;06659 P002.0714;07412 P002.0736;08342 P002.0717;09091 P002.0730;09220 P002.0718;09746 P002.0749;09858 P002.0721;10278 P002.0732;10477 P002.0722;10932 P002.0747;10998 P002.0725;11199 P002.0734;11424 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (194767) 33554432, degreeTerms% "01278 1;01290 -1;04071 -1;05495 -1;05542 -1;08342 -1;04321 -1;06659 -1;06712 -1;09220 -1;07248 -1;09858 -1;09906 -1;10998 -1;07783 -1;10477 -1;10532 -1;11424 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01290 P002.0708;04071 P002.0711;04321 P002.0712;05495 P002.0713;06659 P002.0714;05542 P002.0715;06712 P002.0716;08342 P002.0717;09220 P002.0718;07248 P002.0719;07783 P002.0720;09858 P002.0721;10477 P002.0722;09906 P002.0723;10532 P002.0724;10998 P002.0725;11424 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1539563) 67108864, degreeTerms% "01278 1;01280 -1;05015 -1;07412 -1;05542 -1;08342 -1;06258 -1;09091 -1;06712 -1;09220 -1;09760 -1;10932 -1;09906 -1;10998 -1;10309 -1;11199 -1;10532 -1;11424 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01280 P002.0708;05015 P002.0739;05542 P002.0715;06258 P002.0729;06712 P002.0716;07412 P002.0736;08342 P002.0717;09091 P002.0730;09220 P002.0718;09760 P002.0740;09906 P002.0723;10309 P002.0733;10532 P002.0724;10932 P002.0747;10998 P002.0725;11199 P002.0734;11424 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1565481) 67108864, degreeTerms% "01278 1;01285 -1;04213 -1;06211 -1;04321 -1;06659 -1;06258 -1;09091 -1;06712 -1;09220 -1;07596 -1;10278 -1;07783 -1;10477 -1;10309 -1;11199 -1;10532 -1;11424 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01285 P002.0708;04213 P002.0727;04321 P002.0712;06211 P002.0728;06659 P002.0714;06258 P002.0729;06712 P002.0716;09091 P002.0730;09220 P002.0718;07596 P002.0731;07783 P002.0720;10278 P002.0732;10477 P002.0722;10309 P002.0733;10532 P002.0724;11199 P002.0734;11424 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6537079) 67108864, degreeTerms% "01278 1;01279 -1;07039 -1;09746 -1;07248 -1;09858 -1;09760 -1;10932 -1;09906 -1;10998 -1;07596 -1;10278 -1;07783 -1;10477 -1;10309 -1;11199 -1;10532 -1;11424 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01279 P002.0708;07039 P002.0741;07248 P002.0719;07596 P002.0731;07783 P002.0720;09746 P002.0749;09858 P002.0721;10278 P002.0732;10477 P002.0722;09760 P002.0740;09906 P002.0723;10309 P002.0733;10532 P002.0724;10932 P002.0747;10998 P002.0725;11199 P002.0734;11424 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1518979) 33554432, degreeTerms% "04990 1;04993 -1;16260 -1;16912 -1;17056 -1;18467 -2;18019 -1;21927 -1;22547 -1;18277 -1;22226 -2;19198 -1;22809 -2;25641 -1;25783 -2;26116 -1;26663 -2;22079 -1;24756 -1;22709 -1;26597 -1;27474 -1;27744 -1;27788 -1;27913 -2;27847 -1;28010 -1;28061 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04993 R002.0777;16260 R002.0778;16912 R002.0779;17056 R002.0780;18467 R002.0781;18019 R002.0782;18467 R002.0783;21927 R002.0784;22547 R002.0785;18277 R002.0786;22226 R002.0787;19198 R002.0788;22809 R002.0789;25641 R002.0790;25783 R002.0791;26116 R002.0792;26663 R002.0793;22079 R002.0794;22226 R002.0795;24756 R002.0796;25783 R002.0797;22709 R002.0798;22809 R002.0799;26597 R002.0800;26663 R002.0801;27474 R002.0802;27744 R002.0803;27788 R002.0804;27913 R002.0805;27847 R002.0806;27913 R002.0807;28010 R002.0808;28061 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1518979) 33554432, degreeTerms% "04990 1;04993 -1;16260 -1;16912 -1;18019 -1;18467 -2;17056 -1;21927 -1;22547 -1;22079 -1;22226 -2;22709 -1;22809 -2;24756 -1;25783 -2;26597 -1;26663 -2;18277 -1;25641 -1;19198 -1;26116 -1;27474 -1;27744 -1;27847 -1;27913 -2;27788 -1;28010 -1;28061 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04993 R002.0777;16260 R002.0778;16912 R002.0779;17056 R002.0780;18467 R002.0781;18019 R002.0782;18467 R002.0783;21927 R002.0784;22547 R002.0785;18277 R002.0786;22226 R002.0787;19198 R002.0788;22809 R002.0789;25641 R002.0790;25783 R002.0791;26116 R002.0792;26663 R002.0793;22079 R002.0794;22226 R002.0795;24756 R002.0796;25783 R002.0797;22709 R002.0798;22809 R002.0799;26597 R002.0800;26663 R002.0801;27474 R002.0802;27744 R002.0803;27788 R002.0804;27913 R002.0805;27847 R002.0806;27913 R002.0807;28010 R002.0808;28061 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-328857) 33554432, degreeTerms% "04990 1;04992 -1;16859 -1;17056 -1;18019 -1;18467 -1;21801 -1;21927 -2;22547 -1;19017 -1;19198 -1;22709 -1;22809 -1;26061 -2;26116 -2;26597 -2;26663 -2;24627 -1;24756 -1;25641 -1;25783 -1;27757 -1;27788 -1;27847 -1;27913 -1;27952 -1;28010 -2;28061 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04992 R002.0777;16859 R002.0810;17056 R002.0780;18019 R002.0811;18467 R002.0781;21801 R002.0812;21927 R002.0784;21927 R002.0813;22547 R002.0785;19017 R002.0814;19198 R002.0788;22709 R002.0815;22809 R002.0789;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;24627 R002.0818;24756 R002.0796;25641 R002.0819;25783 R002.0797;26061 R002.0820;26597 R002.0800;26116 R002.0821;26663 R002.0801;27757 R002.0822;27788 R002.0804;27847 R002.0823;27913 R002.0805;27952 R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-328857) 33554432, degreeTerms% "04990 1;04992 -1;16859 -1;18019 -1;17056 -1;18467 -1;21801 -1;21927 -2;22547 -1;24627 -1;25641 -1;24756 -1;25783 -1;26061 -2;26116 -2;26597 -2;26663 -2;19017 -1;22709 -1;19198 -1;22809 -1;27757 -1;27847 -1;27788 -1;27913 -1;27952 -1;28010 -2;28061 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04992 R002.0777;16859 R002.0810;17056 R002.0780;18019 R002.0811;18467 R002.0781;21801 R002.0812;21927 R002.0784;21927 R002.0813;22547 R002.0785;19017 R002.0814;19198 R002.0788;22709 R002.0815;22809 R002.0789;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;24627 R002.0818;24756 R002.0796;25641 R002.0819;25783 R002.0797;26061 R002.0820;26597 R002.0800;26116 R002.0821;26663 R002.0801;27757 R002.0822;27788 R002.0804;27847 R002.0823;27913 R002.0805;27952 R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1378003) 67108864, degreeTerms% "04990 1;04991 -1;18055 -1;18277 -1;22079 -1;22226 -1;19017 -1;19198 -1;22709 -1;22809 -1;24627 -1;25641 -1;24756 -1;25783 -1;26061 -1;26116 -1;26597 -1;26663 -1;27444 -1;27474 -2;27744 -1;27757 -2;27788 -2;27847 -2;27913 -2;27952 -1;28010 -2;28061 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04991 R002.0777;18055 R002.0826;18277 R002.0786;22079 R002.0827;22226 R002.0787;19017 R002.0814;19198 R002.0788;22709 R002.0815;22809 R002.0789;24627 R002.0828;25641 R002.0790;24756 R002.0829;25783 R002.0791;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;27444 R002.0830;27474 R002.0802;27474 R002.0831;27744 R002.0803;27757 R002.0822;27788 R002.0804;27847 R002.0823;27913 R002.0805;27757 R002.0832;27847 R002.0806;27788 R002.0833;27913 R002.0807;27952 R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1378003) 67108864, degreeTerms% "04990 1;04991 -1;18055 -1;22079 -1;18277 -1;22226 -1;24627 -1;24756 -1;25641 -1;25783 -1;19017 -1;22709 -1;19198 -1;22809 -1;26061 -1;26597 -1;26116 -1;26663 -1;27444 -1;27474 -2;27744 -1;27757 -2;27788 -2;27847 -2;27913 -2;27952 -1;28010 -2;28061 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04991 R002.0777;18055 R002.0826;18277 R002.0786;22079 R002.0827;22226 R002.0787;19017 R002.0814;19198 R002.0788;22709 R002.0815;22809 R002.0789;24627 R002.0828;25641 R002.0790;24756 R002.0829;25783 R002.0791;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;27444 R002.0830;27474 R002.0802;27474 R002.0831;27744 R002.0803;27757 R002.0822;27788 R002.0804;27847 R002.0823;27913 R002.0805;27757 R002.0832;27847 R002.0806;27788 R002.0833;27913 R002.0807;27952 R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5106997) 67108864, degreeTerms% "00503 1;00510 -1;01306 -1;02584 -1;01723 -1;03144 -1;02582 -1;03160 -1;03142 -1;03624 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00510 P002.0695;01306 P002.0708;01723 P002.0709;02582 P002.0697;03142 P002.0699;02584 P002.0705;03144 P002.0707;03160 P002.0701;03624 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (8553) 16777216, degreeTerms% "00503 1;00504 -1;01348 -1;02584 -1;02713 -1;03144 -1;01735 -1;03160 -1;03242 -1;03624 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00504 P002.0695;01348 P002.0704;02584 P002.0705;02713 P002.0742;03144 P002.0707;01735 P002.0700;03160 P002.0701;03242 P002.0702;03624 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-915245) 33554432, degreeTerms% "00503 1;00507 -1;01439 -1;01723 -1;02713 -1;03144 -1;02704 -1;03142 -1;03242 -1;03624 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00507 P002.0695;01439 P002.0710;01723 P002.0709;02704 P002.0698;03142 P002.0699;02713 P002.0742;03144 P002.0707;03242 P002.0702;03624 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2035851) 33554432, degreeTerms% "00503 1;00505 -1;01343 -1;02582 -1;01735 -1;03160 -1;02704 -1;03142 -1;03242 -1;03624 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00505 P002.0695;01343 P002.0696;02582 P002.0697;02704 P002.0698;03142 P002.0699;01735 P002.0700;03160 P002.0701;03242 P002.0702;03624 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-72499) 8388608, degreeTerms% "01336 1;01339 -1;05000 -1;05523 -1;07419 -1;08376 -1;06232 -1;06686 -1;09114 -1;09261 -1;09753 -1;09893 -1;10945 -1;11036 -1;10296 -1;10519 -1;11219 -1;11444 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01339 P002.0708;05000 P002.0751;05523 P002.0713;06232 P002.0728;06686 P002.0714;07419 P002.0736;08376 P002.0717;09114 P002.0730;09261 P002.0718;09753 P002.0737;09893 P002.0721;10296 P002.0732;10519 P002.0722;10945 P002.0738;11036 P002.0725;11219 P002.0734;11444 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-33469) 16777216, degreeTerms% "01336 1;01348 -1;04089 -1;05523 -1;05577 -1;08376 -1;04339 -1;06686 -1;06731 -1;09261 -1;07259 -1;09893 -1;09941 -1;11036 -1;07803 -1;10519 -1;10574 -1;11444 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01348 P002.0708;04089 P002.0711;04339 P002.0712;05523 P002.0713;06686 P002.0714;05577 P002.0715;06731 P002.0716;08376 P002.0717;09261 P002.0718;07259 P002.0719;07803 P002.0720;09893 P002.0721;10519 P002.0722;09941 P002.0723;10574 P002.0724;11036 P002.0725;11444 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2339269) 67108864, degreeTerms% "01336 1;01338 -1;05040 -1;07419 -1;05577 -1;08376 -1;06286 -1;09114 -1;06731 -1;09261 -1;09787 -1;10945 -1;09941 -1;11036 -1;10349 -1;11219 -1;10574 -1;11444 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01338 P002.0708;05040 P002.0739;05577 P002.0715;06286 P002.0729;06731 P002.0716;07419 P002.0736;08376 P002.0717;09114 P002.0730;09261 P002.0718;09787 P002.0740;09941 P002.0723;10349 P002.0733;10574 P002.0724;10945 P002.0738;11036 P002.0725;11219 P002.0734;11444 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1105643) 67108864, degreeTerms% "01336 1;01343 -1;04232 -1;06232 -1;04339 -1;06686 -1;06286 -1;09114 -1;06731 -1;09261 -1;07609 -1;10296 -1;07803 -1;10519 -1;10349 -1;11219 -1;10574 -1;11444 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01343 P002.0708;04232 P002.0727;04339 P002.0712;06232 P002.0728;06686 P002.0714;06286 P002.0729;06731 P002.0716;09114 P002.0730;09261 P002.0718;07609 P002.0731;07803 P002.0720;10296 P002.0732;10519 P002.0722;10349 P002.0733;10574 P002.0724;11219 P002.0734;11444 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-269529) 8388608, degreeTerms% "01336 1;01337 -1;07052 -1;09753 -1;07259 -1;09893 -1;09787 -1;10945 -1;09941 -1;11036 -1;07609 -1;10296 -1;07803 -1;10519 -1;10349 -1;11219 -1;10574 -1;11444 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01337 P002.0708;07052 P002.0741;07259 P002.0719;07609 P002.0731;07803 P002.0720;09753 P002.0737;09893 P002.0721;10296 P002.0732;10519 P002.0722;09787 P002.0740;09941 P002.0723;10349 P002.0733;10574 P002.0724;10945 P002.0738;11036 P002.0725;11219 P002.0734;11444 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2743155) 67108864, degreeTerms% "01296 1;01306 -1;04076 -1;05502 -1;04327 -1;06672 -1;05500 -1;08348 -1;06670 -1;09226 -1;07253 -1;09865 -1;07789 -1;10484 -1;09864 -1;11004 -1;10483 -1;11430 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01306 P002.0708;04076 P002.0711;04327 P002.0712;05500 P002.0713;06670 P002.0714;05502 P002.0715;06672 P002.0716;08348 P002.0717;09226 P002.0718;07253 P002.0719;07789 P002.0720;09864 P002.0721;10483 P002.0722;09865 P002.0723;10484 P002.0724;11004 P002.0725;11430 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-702349) 16777216, degreeTerms% "01296 1;01298 -1;04999 -1;05502 -1;06218 -1;06672 -1;07424 -1;08348 -1;09096 -1;09226 -1;09750 -1;09865 -1;10284 -1;10484 -1;10935 -1;11004 -1;11205 -1;11430 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01298 P002.0708;04999 P002.0739;05502 P002.0715;06218 P002.0729;06672 P002.0716;07424 P002.0736;08348 P002.0717;09096 P002.0730;09226 P002.0718;09750 P002.0740;09865 P002.0723;10284 P002.0733;10484 P002.0724;10935 P002.0747;11004 P002.0725;11205 P002.0734;11430 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-173191) 4194304, degreeTerms% "01296 1;01302 -1;04219 -1;04327 -1;06218 -1;06672 -1;06216 -1;06670 -1;09096 -1;09226 -1;07602 -1;07789 -1;10284 -1;10484 -1;10283 -1;10483 -1;11205 -1;11430 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01302 P002.0708;04219 P002.0727;04327 P002.0712;06216 P002.0728;06670 P002.0714;06218 P002.0729;06672 P002.0716;09096 P002.0730;09226 P002.0718;07602 P002.0731;07789 P002.0720;10283 P002.0744;10483 P002.0722;10284 P002.0733;10484 P002.0724;11205 P002.0734;11430 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1963793) 33554432, degreeTerms% "01296 1;01299 -1;04997 -1;05500 -1;07424 -1;08348 -1;06216 -1;06670 -1;09096 -1;09226 -1;09749 -1;09864 -1;10935 -1;11004 -1;10283 -1;10483 -1;11205 -1;11430 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01299 P002.0708;04997 P002.0735;05500 P002.0713;06216 P002.0728;06670 P002.0714;07424 P002.0736;08348 P002.0717;09096 P002.0730;09226 P002.0718;09749 P002.0746;09864 P002.0721;10283 P002.0744;10483 P002.0722;10935 P002.0747;11004 P002.0725;11205 P002.0734;11430 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2198147) 16777216, degreeTerms% "01296 1;01297 -1;07045 -1;07253 -1;09750 -1;09865 -1;07602 -1;07789 -1;10284 -1;10484 -1;09749 -1;09864 -1;10935 -1;11004 -1;10283 -1;10483 -1;11205 -1;11430 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01297 P002.0708;07045 P002.0741;07253 P002.0719;07602 P002.0731;07789 P002.0720;09749 P002.0746;09864 P002.0721;10283 P002.0744;10483 P002.0722;09750 P002.0740;09865 P002.0723;10284 P002.0733;10484 P002.0724;10935 P002.0747;11004 P002.0725;11205 P002.0734;11430 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4396135) 67108864, degreeTerms% "04994 1;05000 -1;16261 -1;16913 -1;17057 -1;18469 -1;18020 -1;18471 -1;21928 -1;22549 -1;18278 -1;22228 -1;19200 -1;22811 -1;25642 -1;25785 -1;26117 -1;26664 -1;22082 -1;22230 -1;24759 -1;25788 -1;22712 -1;22813 -1;26604 -1;26670 -1;27475 -1;27745 -1;27789 -1;27914 -1;27850 -1;27916 -1;28011 -1;28062 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05000 R002.0834;16261 R002.0778;16913 R002.0779;17057 R002.0780;18469 R002.0781;18020 R002.0782;18471 R002.0783;21928 R002.0784;22549 R002.0785;18278 R002.0835;22228 R002.0787;19200 R002.0788;22811 R002.0789;25642 R002.0790;25785 R002.0791;26117 R002.0792;26664 R002.0793;22082 R002.0794;22230 R002.0795;24759 R002.0796;25788 R002.0797;22712 R002.0798;22813 R002.0799;26604 R002.0800;26670 R002.0801;27475 R002.0802;27745 R002.0803;27789 R002.0804;27914 R002.0805;27850 R002.0806;27916 R002.0807;28011 R002.0808;28062 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3553257) 33554432, degreeTerms% "04994 1;04999 -1;16263 -1;16913 -1;18023 -1;18469 -1;17059 -1;18471 -1;21930 -1;22549 -1;22080 -1;22228 -1;22710 -1;22811 -1;24760 -1;25785 -1;26598 -1;26664 -1;18280 -1;22230 -1;25644 -1;25788 -1;19202 -1;22813 -1;26122 -1;26670 -1;27479 -1;27745 -1;27848 -1;27914 -1;27794 -1;27916 -1;28013 -1;28062 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04999 R002.0834;16263 R002.0836;16913 R002.0779;18023 R002.0811;18469 R002.0781;17059 R002.0837;18471 R002.0783;21930 R002.0813;22549 R002.0785;22080 R002.0827;22228 R002.0787;22710 R002.0815;22811 R002.0789;24760 R002.0829;25785 R002.0791;26598 R002.0817;26664 R002.0793;18280 R002.0838;22230 R002.0795;25644 R002.0839;25788 R002.0797;19202 R002.0840;22813 R002.0799;26122 R002.0821;26670 R002.0801;27479 R002.0831;27745 R002.0803;27848 R002.0823;27914 R002.0805;27794 R002.0833;27916 R002.0807;28013 R002.0825;28062 R002.0809"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-9761961) 67108864, degreeTerms% "04994 1;04998 -1;16860 -1;17057 -1;18023 -1;18469 -1;21802 -1;21928 -1;21930 -1;22549 -1;19018 -1;19200 -1;22710 -1;22811 -1;26062 -1;26117 -1;26598 -1;26664 -1;24629 -1;24759 -1;25644 -1;25788 -1;26067 -1;26604 -1;26122 -1;26670 -1;27758 -1;27789 -1;27848 -1;27914 -1;27953 -1;28011 -1;28013 -1;28062 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04998 R002.0834;16860 R002.0810;17057 R002.0780;18023 R002.0811;18469 R002.0781;21802 R002.0812;21928 R002.0784;21930 R002.0813;22549 R002.0785;19018 R002.0814;19200 R002.0788;22710 R002.0815;22811 R002.0789;26062 R002.0816;26117 R002.0792;26598 R002.0817;26664 R002.0793;24629 R002.0818;24759 R002.0796;25644 R002.0839;25788 R002.0797;26067 R002.0820;26604 R002.0800;26122 R002.0821;26670 R002.0801;27758 R002.0822;27789 R002.0804;27848 R002.0823;27914 R002.0805;27953 R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-9744421) 67108864, degreeTerms% "04994 1;04997 -1;16862 -1;18020 -1;17059 -1;18471 -1;21802 -1;21928 -1;21930 -1;22549 -1;24630 -1;25642 -1;24760 -1;25785 -1;26062 -1;26117 -1;26598 -1;26664 -1;19020 -1;22712 -1;19202 -1;22813 -1;26067 -1;26604 -1;26122 -1;26670 -1;27763 -1;27850 -1;27794 -1;27916 -1;27953 -1;28011 -1;28013 -1;28062 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04997 R002.0834;16862 R002.0841;18020 R002.0782;17059 R002.0837;18471 R002.0783;21802 R002.0812;21928 R002.0784;21930 R002.0813;22549 R002.0785;24630 R002.0828;25642 R002.0790;24760 R002.0829;25785 R002.0791;26062 R002.0816;26117 R002.0792;26598 R002.0817;26664 R002.0793;19020 R002.0842;22712 R002.0798;19202 R002.0840;22813 R002.0799;26067 R002.0820;26604 R002.0800;26122 R002.0821;26670 R002.0801;27763 R002.0832;27850 R002.0806;27794 R002.0833;27916 R002.0807;27953 R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (322939) 16777216, degreeTerms% "04994 1;04996 -1;18056 -1;18278 -1;22080 -1;22228 -1;19018 -1;19200 -1;22710 -1;22811 -1;24630 -1;25642 -1;24760 -1;25785 -1;26062 -1;26117 -1;26598 -1;26664 -1;27445 -1;27475 -1;27479 -1;27745 -1;27758 -1;27789 -1;27848 -1;27914 -1;27763 -1;27850 -1;27794 -1;27916 -1;27953 -1;28011 -1;28013 -1;28062 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04996 R002.0834;18056 R002.0826;18278 R002.0835;22080 R002.0827;22228 R002.0787;19018 R002.0814;19200 R002.0788;22710 R002.0815;22811 R002.0789;24630 R002.0828;25642 R002.0790;24760 R002.0829;25785 R002.0791;26062 R002.0816;26117 R002.0792;26598 R002.0817;26664 R002.0793;27445 R002.0830;27475 R002.0802;27479 R002.0831;27745 R002.0803;27758 R002.0822;27789 R002.0804;27848 R002.0823;27914 R002.0805;27763 R002.0832;27850 R002.0806;27794 R002.0833;27916 R002.0807;27953 R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1212267) 67108864, degreeTerms% "04994 1;04995 -1;18060 -1;22082 -1;18280 -1;22230 -1;24629 -1;24759 -1;25644 -1;25788 -1;19020 -1;22712 -1;19202 -1;22813 -1;26067 -1;26604 -1;26122 -1;26670 -1;27445 -1;27475 -1;27479 -1;27745 -1;27758 -1;27789 -1;27848 -1;27914 -1;27763 -1;27850 -1;27794 -1;27916 -1;27953 -1;28011 -1;28013 -1;28062 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04995 R002.0834;18060 R002.0843;22082 R002.0794;18280 R002.0838;22230 R002.0795;24629 R002.0818;24759 R002.0796;25644 R002.0839;25788 R002.0797;19020 R002.0842;22712 R002.0798;19202 R002.0840;22813 R002.0799;26067 R002.0820;26604 R002.0800;26122 R002.0821;26670 R002.0801;27445 R002.0830;27475 R002.0802;27479 R002.0831;27745 R002.0803;27758 R002.0822;27789 R002.0804;27848 R002.0823;27914 R002.0805;27763 R002.0832;27850 R002.0806;27794 R002.0833;27916 R002.0807;27953 R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (31903) 33554432, degreeTerms% "01315 1;01327 -1;04083 -1;05516 -1;04333 -1;06679 -1;05556 -1;08362 -1;06718 -1;09233 -1;07228 -1;09872 -1;07757 -1;10491 -1;09913 -1;11011 -1;10539 -1;11437 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01327 P002.0708;04083 P002.0711;04333 P002.0712;05516 P002.0713;06679 P002.0714;05556 P002.0715;06718 P002.0716;08362 P002.0717;09233 P002.0718;07228 P002.0719;07757 P002.0720;09872 P002.0721;10491 P002.0722;09913 P002.0723;10539 P002.0724;11011 P002.0725;11437 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1234905) 33554432, degreeTerms% "01315 1;01318 -1;05006 -1;05516 -1;06225 -1;06679 -1;07437 -1;08362 -1;09102 -1;09233 -1;09750 -1;09872 -1;10284 -1;10491 -1;10942 -1;11011 -1;11212 -1;11437 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01318 P002.0708;05006 P002.0735;05516 P002.0713;06225 P002.0728;06679 P002.0714;07437 P002.0736;08362 P002.0717;09102 P002.0730;09233 P002.0718;09750 P002.0749;09872 P002.0721;10284 P002.0732;10491 P002.0722;10942 P002.0747;11011 P002.0725;11212 P002.0734;11437 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2937743) 67108864, degreeTerms% "01315 1;01322 -1;04226 -1;04333 -1;06225 -1;06679 -1;06265 -1;06718 -1;09102 -1;09233 -1;07572 -1;07757 -1;10284 -1;10491 -1;10315 -1;10539 -1;11212 -1;11437 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01322 P002.0708;04226 P002.0727;04333 P002.0712;06225 P002.0728;06679 P002.0714;06265 P002.0729;06718 P002.0716;09102 P002.0730;09233 P002.0718;07572 P002.0731;07757 P002.0720;10284 P002.0732;10491 P002.0722;10315 P002.0748;10539 P002.0724;11212 P002.0734;11437 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (4875339) 67108864, degreeTerms% "01315 1;01317 -1;05022 -1;05556 -1;07437 -1;08362 -1;06265 -1;06718 -1;09102 -1;09233 -1;09766 -1;09913 -1;10942 -1;11011 -1;10315 -1;10539 -1;11212 -1;11437 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01317 P002.0708;05022 P002.0739;05556 P002.0715;06265 P002.0729;06718 P002.0716;07437 P002.0736;08362 P002.0717;09102 P002.0730;09233 P002.0718;09766 P002.0750;09913 P002.0723;10315 P002.0748;10539 P002.0724;10942 P002.0747;11011 P002.0725;11212 P002.0734;11437 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1977107) 16777216, degreeTerms% "01315 1;01316 -1;07019 -1;07228 -1;09750 -1;09872 -1;07572 -1;07757 -1;10284 -1;10491 -1;09766 -1;09913 -1;10942 -1;11011 -1;10315 -1;10539 -1;11212 -1;11437 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01316 P002.0708;07019 P002.0741;07228 P002.0719;07572 P002.0731;07757 P002.0720;09750 P002.0749;09872 P002.0721;10284 P002.0732;10491 P002.0722;09766 P002.0750;09913 P002.0723;10315 P002.0748;10539 P002.0724;10942 P002.0747;11011 P002.0725;11212 P002.0734;11437 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-258707) 8388608, degreeTerms% "05001 1;05007 -1;16262 -1;16915 -1;17058 -1;18470 -1;18022 -1;18473 -1;21929 -1;22550 -1;18279 -1;22229 -1;19201 -1;22812 -1;25643 -1;25786 -1;26118 -1;26665 -1;22084 -1;22233 -1;24758 -1;25789 -1;22716 -1;22817 -1;26605 -1;26671 -1;27476 -1;27746 -1;27790 -1;27915 -1;27851 -1;27917 -1;28012 -1;28063 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05007 R002.0834;16262 R002.0778;16915 R002.0779;17058 R002.0780;18470 R002.0781;18022 R002.0782;18473 R002.0783;21929 R002.0784;22550 R002.0785;18279 R002.0786;22229 R002.0787;19201 R002.0788;22812 R002.0789;25643 R002.0790;25786 R002.0791;26118 R002.0792;26665 R002.0793;22084 R002.0794;22233 R002.0795;24758 R002.0796;25789 R002.0797;22716 R002.0798;22817 R002.0799;26605 R002.0800;26671 R002.0801;27476 R002.0802;27746 R002.0803;27790 R002.0804;27915 R002.0805;27851 R002.0806;27917 R002.0807;28012 R002.0808;28063 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1021447) 33554432, degreeTerms% "05001 1;05006 -1;16264 -1;16915 -1;18024 -1;18470 -1;17061 -1;18473 -1;21931 -1;22550 -1;22081 -1;22229 -1;22711 -1;22812 -1;24763 -1;25786 -1;26599 -1;26665 -1;18280 -1;22233 -1;25644 -1;25789 -1;19205 -1;22817 -1;26124 -1;26671 -1;27481 -1;27746 -1;27849 -1;27915 -1;27796 -1;27917 -1;28014 -1;28063 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05006 R002.0834;16264 R002.0836;16915 R002.0779;18024 R002.0811;18470 R002.0781;17061 R002.0837;18473 R002.0783;21931 R002.0813;22550 R002.0785;22081 R002.0827;22229 R002.0787;22711 R002.0815;22812 R002.0789;24763 R002.0829;25786 R002.0791;26599 R002.0817;26665 R002.0793;18280 R002.0844;22233 R002.0795;25644 R002.0819;25789 R002.0797;19205 R002.0840;22817 R002.0799;26124 R002.0821;26671 R002.0801;27481 R002.0831;27746 R002.0803;27849 R002.0823;27915 R002.0805;27796 R002.0833;27917 R002.0807;28014 R002.0825;28063 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7744161) 67108864, degreeTerms% "05001 1;05005 -1;16861 -1;17058 -1;18024 -1;18470 -1;21803 -1;21929 -1;21931 -1;22550 -1;19019 -1;19201 -1;22711 -1;22812 -1;26063 -1;26118 -1;26599 -1;26665 -1;24628 -1;24758 -1;25644 -1;25789 -1;26069 -1;26605 -1;26124 -1;26671 -1;27759 -1;27790 -1;27849 -1;27915 -1;27954 -1;28012 -1;28014 -1;28063 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05005 R002.0834;16861 R002.0810;17058 R002.0780;18024 R002.0811;18470 R002.0781;21803 R002.0812;21929 R002.0784;21931 R002.0813;22550 R002.0785;19019 R002.0814;19201 R002.0788;22711 R002.0815;22812 R002.0789;26063 R002.0816;26118 R002.0792;26599 R002.0817;26665 R002.0793;24628 R002.0818;24758 R002.0796;25644 R002.0819;25789 R002.0797;26069 R002.0820;26605 R002.0800;26124 R002.0821;26671 R002.0801;27759 R002.0822;27790 R002.0804;27849 R002.0823;27915 R002.0805;27954 R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-70889) 4194304, degreeTerms% "05001 1;05004 -1;16865 -1;18022 -1;17061 -1;18473 -1;21803 -1;21929 -1;21931 -1;22550 -1;24633 -1;25643 -1;24763 -1;25786 -1;26063 -1;26118 -1;26599 -1;26665 -1;19023 -1;22716 -1;19205 -1;22817 -1;26069 -1;26605 -1;26124 -1;26671 -1;27765 -1;27851 -1;27796 -1;27917 -1;27954 -1;28012 -1;28014 -1;28063 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05004 R002.0834;16865 R002.0841;18022 R002.0782;17061 R002.0837;18473 R002.0783;21803 R002.0812;21929 R002.0784;21931 R002.0813;22550 R002.0785;24633 R002.0828;25643 R002.0790;24763 R002.0829;25786 R002.0791;26063 R002.0816;26118 R002.0792;26599 R002.0817;26665 R002.0793;19023 R002.0842;22716 R002.0798;19205 R002.0840;22817 R002.0799;26069 R002.0820;26605 R002.0800;26124 R002.0821;26671 R002.0801;27765 R002.0832;27851 R002.0806;27796 R002.0833;27917 R002.0807;27954 R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-758353) 67108864, degreeTerms% "05001 1;05003 -1;18057 -1;18279 -1;22081 -1;22229 -1;19019 -1;19201 -1;22711 -1;22812 -1;24633 -1;25643 -1;24763 -1;25786 -1;26063 -1;26118 -1;26599 -1;26665 -1;27446 -1;27476 -1;27481 -1;27746 -1;27759 -1;27790 -1;27849 -1;27915 -1;27765 -1;27851 -1;27796 -1;27917 -1;27954 -1;28012 -1;28014 -1;28063 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05003 R002.0834;18057 R002.0826;18279 R002.0786;22081 R002.0827;22229 R002.0787;19019 R002.0814;19201 R002.0788;22711 R002.0815;22812 R002.0789;24633 R002.0828;25643 R002.0790;24763 R002.0829;25786 R002.0791;26063 R002.0816;26118 R002.0792;26599 R002.0817;26665 R002.0793;27446 R002.0830;27476 R002.0802;27481 R002.0831;27746 R002.0803;27759 R002.0822;27790 R002.0804;27849 R002.0823;27915 R002.0805;27765 R002.0832;27851 R002.0806;27796 R002.0833;27917 R002.0807;27954 R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3722489) 67108864, degreeTerms% "05001 1;05002 -1;18058 -1;22084 -1;18280 -1;22233 -1;24628 -1;24758 -1;25644 -1;25789 -1;19023 -1;22716 -1;19205 -1;22817 -1;26069 -1;26605 -1;26124 -1;26671 -1;27446 -1;27476 -1;27481 -1;27746 -1;27759 -1;27790 -1;27849 -1;27915 -1;27765 -1;27851 -1;27796 -1;27917 -1;27954 -1;28012 -1;28014 -1;28063 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05002 R002.0834;18058 R002.0843;22084 R002.0794;18280 R002.0844;22233 R002.0795;24628 R002.0818;24758 R002.0796;25644 R002.0819;25789 R002.0797;19023 R002.0842;22716 R002.0798;19205 R002.0840;22817 R002.0799;26069 R002.0820;26605 R002.0800;26124 R002.0821;26671 R002.0801;27446 R002.0830;27476 R002.0802;27481 R002.0831;27746 R002.0803;27759 R002.0822;27790 R002.0804;27849 R002.0823;27915 R002.0805;27765 R002.0832;27851 R002.0806;27796 R002.0833;27917 R002.0807;27954 R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1405253) 67108864, degreeTerms% "00519 1;00520 -1;01369 -1;02619 -1;01747 -1;03194 -2;02672 -1;03187 -1;03636 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00520 P002.0762;01369 P002.0756;01747 P002.0709;02672 P002.0698;03187 P002.0699;02619 P002.0706;03194 P002.0753;03194 P002.0754;03636 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1405253) 67108864, degreeTerms% "00519 1;00520 -1;01369 -1;02619 -1;02672 -1;03194 -2;01747 -1;03187 -1;03636 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00520 P002.0762;01369 P002.0756;01747 P002.0709;02672 P002.0698;03187 P002.0699;02619 P002.0706;03194 P002.0753;03194 P002.0754;03636 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-147961) 33554432, degreeTerms% "00519 1;00522 -1;01363 -1;01747 -1;02672 -1;03194 -1;02613 -1;03187 -2;03636 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00522 P002.0762;01363 P002.0708;01747 P002.0709;02613 P002.0697;03187 P002.0699;02672 P002.0705;03194 P002.0753;03187 P002.0701;03636 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-147961) 33554432, degreeTerms% "00519 1;00522 -1;01363 -1;02672 -1;01747 -1;03194 -1;02613 -1;03187 -2;03636 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00522 P002.0762;01363 P002.0708;01747 P002.0709;02613 P002.0697;03187 P002.0699;02672 P002.0705;03194 P002.0753;03187 P002.0701;03636 P002.0703"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8825361) 67108864, degreeTerms% "01357 1;01360 -1;05011 -1;05537 -1;07431 -1;08390 -1;06246 -1;06700 -1;09121 -1;09268 -1;09757 -1;09900 -1;10955 -1;11043 -1;10303 -1;10526 -1;11226 -1;11451 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01360 P002.0708;05011 P002.0735;05537 P002.0713;06246 P002.0728;06700 P002.0714;07431 P002.0736;08390 P002.0717;09121 P002.0730;09268 P002.0718;09757 P002.0749;09900 P002.0721;10303 P002.0732;10526 P002.0722;10955 P002.0738;11043 P002.0725;11226 P002.0734;11451 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1782783) 67108864, degreeTerms% "01357 1;01369 -1;04095 -1;05537 -1;05563 -1;08390 -1;04346 -1;06700 -1;06724 -1;09268 -1;07265 -1;09900 -1;09934 -1;11043 -1;07810 -1;10526 -1;10567 -1;11451 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01369 P002.0708;04095 P002.0711;04346 P002.0712;05537 P002.0713;06700 P002.0714;05563 P002.0715;06724 P002.0716;08390 P002.0717;09268 P002.0718;07265 P002.0719;07810 P002.0720;09900 P002.0721;10526 P002.0722;09934 P002.0723;10567 P002.0724;11043 P002.0725;11451 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-135585) 67108864, degreeTerms% "01357 1;01359 -1;05028 -1;07431 -1;05563 -1;08390 -1;06272 -1;09121 -1;06724 -1;09268 -1;09783 -1;10955 -1;09934 -1;11043 -1;10342 -1;11226 -1;10567 -1;11451 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01359 P002.0708;05028 P002.0739;05563 P002.0715;06272 P002.0729;06724 P002.0716;07431 P002.0736;08390 P002.0717;09121 P002.0730;09268 P002.0718;09783 P002.0740;09934 P002.0723;10342 P002.0733;10567 P002.0724;10955 P002.0738;11043 P002.0725;11226 P002.0734;11451 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4379879) 33554432, degreeTerms% "01357 1;01364 -1;04236 -1;06246 -1;04346 -1;06700 -1;06272 -1;09121 -1;06724 -1;09268 -1;07613 -1;10303 -1;07810 -1;10526 -1;10342 -1;11226 -1;10567 -1;11451 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01364 P002.0708;04236 P005.1764;04346 P002.0712;06246 P002.0728;06700 P002.0714;06272 P002.0729;06724 P002.0716;09121 P002.0730;09268 P002.0718;07613 P005.1765;07810 P002.0720;10303 P002.0732;10526 P002.0722;10342 P002.0733;10567 P002.0724;11226 P002.0734;11451 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2438309) 16777216, degreeTerms% "01357 1;01358 -1;07059 -1;09757 -1;07265 -1;09900 -1;09783 -1;10955 -1;09934 -1;11043 -1;07613 -1;10303 -1;07810 -1;10526 -1;10342 -1;11226 -1;10567 -1;11451 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01358 P002.0708;07059 P002.0741;07265 P002.0719;07613 P005.1765;07810 P002.0720;09757 P002.0749;09900 P002.0721;10303 P002.0732;10526 P002.0722;09783 P002.0740;09934 P002.0723;10342 P002.0733;10567 P002.0724;10955 P002.0738;11043 P002.0725;11226 P002.0734;11451 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1447155) 67108864, degreeTerms% "05008 1;05011 -1;16265 -1;16916 -1;17060 -1;18475 -2;18025 -1;21932 -1;22552 -1;18281 -1;22231 -2;19204 -1;22815 -2;25646 -1;25792 -2;26123 -1;26672 -2;22083 -1;24762 -1;22714 -1;26606 -1;27480 -1;27747 -1;27795 -1;27918 -2;27852 -1;28015 -1;28064 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05011 R002.0777;16265 R002.0778;16916 R002.0779;17060 R002.0780;18475 R002.0781;18025 R002.0782;18475 R002.0783;21932 R002.0784;22552 R002.0785;18281 R002.0786;22231 R002.0787;19204 R002.0788;22815 R002.0789;25646 R002.0790;25792 R002.0791;26123 R002.0792;26672 R002.0793;22083 R002.0794;22231 R002.0795;24762 R002.0796;25792 R002.0797;22714 R002.0798;22815 R002.0799;26606 R002.0800;26672 R002.0801;27480 R002.0802;27747 R002.0803;27795 R002.0804;27918 R002.0805;27852 R002.0806;27918 R002.0807;28015 R002.0808;28064 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1447155) 67108864, degreeTerms% "05008 1;05011 -1;16265 -1;16916 -1;18025 -1;18475 -2;17060 -1;21932 -1;22552 -1;22083 -1;22231 -2;22714 -1;22815 -2;24762 -1;25792 -2;26606 -1;26672 -2;18281 -1;25646 -1;19204 -1;26123 -1;27480 -1;27747 -1;27852 -1;27918 -2;27795 -1;28015 -1;28064 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05011 R002.0777;16265 R002.0778;16916 R002.0779;17060 R002.0780;18475 R002.0781;18025 R002.0782;18475 R002.0783;21932 R002.0784;22552 R002.0785;18281 R002.0786;22231 R002.0787;19204 R002.0788;22815 R002.0789;25646 R002.0790;25792 R002.0791;26123 R002.0792;26672 R002.0793;22083 R002.0794;22231 R002.0795;24762 R002.0796;25792 R002.0797;22714 R002.0798;22815 R002.0799;26606 R002.0800;26672 R002.0801;27480 R002.0802;27747 R002.0803;27795 R002.0804;27918 R002.0805;27852 R002.0806;27918 R002.0807;28015 R002.0808;28064 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-143789) 1048576, degreeTerms% "05008 1;05010 -1;16863 -1;17060 -1;18025 -1;18475 -1;21804 -1;21932 -2;22552 -1;19022 -1;19204 -1;22714 -1;22815 -1;26068 -2;26123 -2;26606 -2;26672 -2;24632 -1;24762 -1;25646 -1;25792 -1;27764 -1;27795 -1;27852 -1;27918 -1;27955 -1;28015 -2;28064 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05010 R002.0777;16863 R002.0810;17060 R002.0780;18025 R002.0811;18475 R002.0781;21804 R002.0812;21932 R002.0784;21932 R002.0813;22552 R002.0785;19022 R002.0814;19204 R002.0788;22714 R002.0815;22815 R002.0789;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;24632 R002.0818;24762 R002.0796;25646 R002.0819;25792 R002.0797;26068 R002.0820;26606 R002.0800;26123 R002.0821;26672 R002.0801;27764 R002.0822;27795 R002.0804;27852 R002.0823;27918 R002.0805;27955 R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04720
end
