module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R001
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-92205) 33554432, degreeTerms% "04961 1;04966 -1;16256 -1;16902 -1;18011 -1;18445 -1;17026 -1;18456 -1;21918 -1;22537 -1;22031 -1;22156 -1;22657 -1;22722 -1;24698 -1;25754 -1;26505 -1;26560 -1;18211 -1;22167 -1;25636 -1;25772 -1;19044 -1;22740 -1;26022 -1;26593 -1;27416 -1;27439 -1;27544 -1;27599 -1;27506 -1;27606 -1;27686 -1;27721 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04966 R002.0695;16256 R002.0728;16902 R002.0697;18011 R002.0729;18445 R002.0699;17026 R002.0730;18456 R002.0701;21918 R002.0731;22537 R002.0703;22031 R002.0732;22156 R002.0705;22657 R002.0733;22722 R002.0707;24698 R002.0734;25754 R002.0709;26505 R002.0735;26560 R002.0711;18211 R002.0736;22167 R002.0713;25636 R002.0737;25772 R002.0715;19044 R002.0738;22740 R002.0717;26022 R002.0739;26593 R002.0719;27416 R002.0740;27439 R002.0721;27544 R002.0741;27599 R002.0723;27506 R002.0742;27606 R002.0725;27686 R002.0743;27721 R002.0727"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1410705) 67108864, degreeTerms% "04961 1;04965 -1;16681 -1;17018 -1;18011 -1;18445 -1;21789 -1;21908 -1;21918 -1;22537 -1;18923 -1;19029 -1;22657 -1;22722 -1;25962 -1;25997 -1;26505 -1;26560 -1;24471 -1;24693 -1;25636 -1;25772 -1;25974 -1;26538 -1;26022 -1;26593 -1;27458 -1;27499 -1;27544 -1;27599 -1;27630 -1;27679 -1;27686 -1;27721 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04965 R002.0695;16681 R002.0744;17018 R002.0698;18011 R002.0729;18445 R002.0699;21789 R002.0745;21908 R002.0702;21918 R002.0731;22537 R002.0703;18923 R002.0746;19029 R002.0706;22657 R002.0733;22722 R002.0707;25962 R002.0747;25997 R002.0710;26505 R002.0735;26560 R002.0711;24471 R002.0767;24693 R002.0714;25636 R002.0737;25772 R002.0715;25974 R002.0749;26538 R002.0718;26022 R002.0739;26593 R002.0719;27458 R002.0764;27499 R002.0722;27544 R002.0741;27599 R002.0723;27630 R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (438265) 67108864, degreeTerms% "04961 1;04964 -1;16674 -1;17996 -1;17026 -1;18456 -1;21789 -1;21908 -1;21918 -1;22537 -1;24463 -1;25626 -1;24698 -1;25754 -1;25962 -1;25997 -1;26505 -1;26560 -1;18931 -1;22667 -1;19044 -1;22740 -1;25974 -1;26538 -1;26022 -1;26593 -1;27450 -1;27551 -1;27506 -1;27606 -1;27630 -1;27679 -1;27686 -1;27721 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04964 R002.0695;16674 R002.0752;17996 R002.0700;17026 R002.0730;18456 R002.0701;21789 R002.0745;21908 R002.0702;21918 R002.0731;22537 R002.0703;24463 R002.0768;25626 R002.0708;24698 R002.0734;25754 R002.0709;25962 R002.0747;25997 R002.0710;26505 R002.0735;26560 R002.0711;18931 R002.0754;22667 R002.0716;19044 R002.0738;22740 R002.0717;25974 R002.0749;26538 R002.0718;26022 R002.0739;26593 R002.0719;27450 R002.0755;27551 R002.0724;27506 R002.0742;27606 R002.0725;27630 R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (323319) 8388608, degreeTerms% "04961 1;04963 -1;17968 -1;18206 -1;22031 -1;22156 -1;18923 -1;19029 -1;22657 -1;22722 -1;24463 -1;25626 -1;24698 -1;25754 -1;25962 -1;25997 -1;26505 -1;26560 -1;27395 -1;27408 -1;27416 -1;27439 -1;27458 -1;27499 -1;27544 -1;27599 -1;27450 -1;27551 -1;27506 -1;27606 -1;27630 -1;27679 -1;27686 -1;27721 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04963 R002.0695;17968 R002.0756;18206 R002.0704;22031 R002.0732;22156 R002.0705;18923 R002.0746;19029 R002.0706;22657 R002.0733;22722 R002.0707;24463 R002.0768;25626 R002.0708;24698 R002.0734;25754 R002.0709;25962 R002.0747;25997 R002.0710;26505 R002.0735;26560 R002.0711;27395 R002.0769;27408 R002.0720;27416 R002.0740;27439 R002.0721;27458 R002.0764;27499 R002.0722;27544 R002.0741;27599 R002.0723;27450 R002.0755;27551 R002.0724;27506 R002.0742;27606 R002.0725;27630 R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-556397) 33554432, degreeTerms% "04961 1;04962 -1;17974 -1;22040 -1;18211 -1;22167 -1;24471 -1;24693 -1;25636 -1;25772 -1;18931 -1;22667 -1;19044 -1;22740 -1;25974 -1;26538 -1;26022 -1;26593 -1;27395 -1;27408 -1;27416 -1;27439 -1;27458 -1;27499 -1;27544 -1;27599 -1;27450 -1;27551 -1;27506 -1;27606 -1;27630 -1;27679 -1;27686 -1;27721 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04962 R002.0695;17974 R002.0758;22040 R002.0712;18211 R002.0736;22167 R002.0713;24471 R002.0767;24693 R002.0714;25636 R002.0737;25772 R002.0715;18931 R002.0754;22667 R002.0716;19044 R002.0738;22740 R002.0717;25974 R002.0749;26538 R002.0718;26022 R002.0739;26593 R002.0719;27395 R002.0769;27408 R002.0720;27416 R002.0740;27439 R002.0721;27458 R002.0764;27499 R002.0722;27544 R002.0741;27599 R002.0723;27450 R002.0755;27551 R002.0724;27506 R002.0742;27606 R002.0725;27630 R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;00002 -1;00027 -1;00074 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 -1;00017 -1;00074 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-144333) 16777216, degreeTerms% "00013 1;00028 -1;00114 -1;00402 -1;00270 -1;00576 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00028 P001.0442;00114 P001.0471;00270 P001.0445;00402 P001.0472;00576 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-14699699) 67108864, degreeTerms% "00013 1;00014 -1;00225 -1;00402 -1;00471 -1;00576 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00014 P001.0442;00225 P001.0450;00402 P001.0472;00471 P001.0446;00576 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1608243) 67108864, degreeTerms% "00013 1;00018 -1;00162 -1;00270 -1;00471 -1;00576 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00018 P001.0442;00162 P001.0444;00270 P001.0445;00471 P001.0446;00576 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (854729) 67108864, degreeTerms% "00219 1;00238 -1;00808 -1;01379 -1;01241 -1;02152 -1;01955 -1;02723 -1;02240 -1;03058 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00238 P001.0464;00808 P001.0452;01241 P001.0453;01379 P001.0454;02152 P001.0455;01955 P001.0456;02240 P001.0457;02723 P001.0458;03058 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4953831) 67108864, degreeTerms% "00219 1;00222 -1;01083 -1;01379 -1;01904 -1;02152 -1;02521 -1;02723 -1;02773 -1;03058 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00222 P001.0464;01083 P001.0460;01379 P001.0454;01904 P002.0640;02152 P001.0455;02521 P001.0473;02723 P001.0458;02773 P001.0463;03058 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6913747) 67108864, degreeTerms% "00219 1;00228 -1;00861 -1;01241 -1;01904 -1;02152 -1;01410 -1;02240 -1;02773 -1;03058 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00228 P001.0464;00861 P002.0641;01241 P001.0453;01904 P002.0640;02152 P001.0455;01410 P001.0466;02240 P001.0457;02773 P001.0463;03058 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (337403) 4194304, degreeTerms% "00219 1;00220 -1;01000 -1;01955 -1;02521 -1;02723 -1;01410 -1;02240 -1;02773 -1;03058 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00220 P001.0464;01000 P001.0474;01955 P001.0456;01410 P001.0466;02240 P001.0457;02521 P001.0473;02723 P001.0458;02773 P001.0463;03058 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1950609) 67108864, degreeTerms% "01076 1;01090 -1;03925 -1;05452 -1;04247 -1;06301 -1;05145 -1;08276 -1;05866 -1;08763 -1;06025 -1;09577 -1;06362 -1;09734 -1;08644 -1;10011 -1;08902 -1;10206 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01090 P001.0608;03925 P001.0609;04247 P001.0610;05145 P001.0611;05866 P001.0612;05452 P002.0646;06301 P001.0614;08276 R001.0460;08763 P001.0616;06025 P001.0617;06362 P001.0618;08644 P001.0619;08902 P001.0620;09577 P001.0621;09734 P001.0622;10011 P001.0623;10206 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9269869) 67108864, degreeTerms% "01076 1;01078 -1;04973 -1;05452 -1;06002 -1;06301 -1;07095 -1;08276 -1;08572 -1;08763 -1;09495 -1;09577 -1;09601 -1;09734 -1;09794 -1;10011 -1;10045 -1;10206 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01078 P001.0608;04973 P001.0637;05452 P002.0646;06002 R002.0693;06301 P001.0614;07095 P001.0634;08276 R001.0460;08572 P001.0628;08763 P001.0616;09495 P002.0643;09577 P001.0621;09601 P002.0642;09734 P001.0622;09794 P002.0647;10011 P001.0623;10045 P001.0632;10206 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-955995) 33554432, degreeTerms% "01076 1;01085 -1;03962 -1;04247 -1;06002 -1;06301 -1;05193 -1;05866 -1;08572 -1;08763 -1;05467 -1;06362 -1;09601 -1;09734 -1;08333 -1;08902 -1;10045 -1;10206 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01085 P001.0608;03962 R002.0694;04247 P001.0610;05193 P001.0626;05866 P001.0612;06002 R002.0693;06301 P001.0614;08572 P001.0628;08763 P001.0616;05467 P001.0629;06362 P001.0618;08333 P001.0630;08902 P001.0620;09601 P002.0642;09734 P001.0622;10045 P001.0632;10206 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4197727) 67108864, degreeTerms% "01076 1;01081 -1;04742 -1;05145 -1;07095 -1;08276 -1;05193 -1;05866 -1;08572 -1;08763 -1;07074 -1;08644 -1;09794 -1;10011 -1;08333 -1;08902 -1;10045 -1;10206 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01081 P001.0608;04742 P001.0633;05145 P001.0611;05193 P001.0626;05866 P001.0612;07095 P001.0634;08276 R001.0460;08572 P001.0628;08763 P001.0616;07074 P001.0635;08644 P001.0619;08333 P001.0630;08902 P001.0620;09794 P002.0647;10011 P001.0623;10045 P001.0632;10206 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2078087) 67108864, degreeTerms% "01076 1;01077 -1;04938 -1;06025 -1;09495 -1;09577 -1;05467 -1;06362 -1;09601 -1;09734 -1;07074 -1;08644 -1;09794 -1;10011 -1;08333 -1;08902 -1;10045 -1;10206 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01077 P001.0608;04938 P002.0644;06025 P001.0617;05467 P001.0629;06362 P001.0618;07074 P001.0635;08644 P001.0619;08333 P001.0630;08902 P001.0620;09495 P002.0643;09577 P001.0621;09601 P002.0642;09734 P001.0622;09794 P002.0647;10011 P001.0623;10045 P001.0632;10206 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1367181) 33554432, degreeTerms% "04968 1;04974 -1;16249 -1;16908 -1;17021 -1;18446 -1;18004 -1;18461 -1;21911 -1;22538 -1;18207 -1;22160 -1;19032 -1;22726 -1;25628 -1;25755 -1;25999 -1;26561 -1;22046 -1;22178 -1;24683 -1;25773 -1;22676 -1;22753 -1;26539 -1;26594 -1;27410 -1;27440 -1;27500 -1;27600 -1;27552 -1;27607 -1;27680 -1;27722 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04974 R002.0695;16249 R002.0696;16908 R002.0697;17021 R002.0698;18446 R002.0699;18004 R002.0700;18461 R002.0701;21911 R002.0702;22538 R002.0703;18207 R002.0770;22160 R002.0705;19032 R002.0706;22726 R002.0707;25628 R002.0708;25755 R002.0709;25999 R002.0710;26561 R002.0711;22046 R002.0712;22178 R002.0713;24683 R002.0714;25773 R002.0715;22676 R002.0716;22753 R002.0717;26539 R002.0718;26594 R002.0719;27410 R002.0720;27440 R002.0721;27500 R002.0722;27600 R002.0723;27552 R002.0724;27607 R002.0725;27680 R002.0726;27722 R002.0727"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2419103) 67108864, degreeTerms% "04968 1;04973 -1;16257 -1;16908 -1;18013 -1;18446 -1;17031 -1;18461 -1;21920 -1;22538 -1;22034 -1;22160 -1;22660 -1;22726 -1;24708 -1;25755 -1;26506 -1;26561 -1;18210 -1;22178 -1;25632 -1;25773 -1;19052 -1;22753 -1;26026 -1;26594 -1;27417 -1;27440 -1;27545 -1;27600 -1;27507 -1;27607 -1;27687 -1;27722 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04973 R002.0695;16257 R002.0728;16908 R002.0697;18013 R002.0729;18446 R002.0699;17031 R002.0730;18461 R002.0701;21920 R002.0731;22538 R002.0703;22034 R002.0732;22160 R002.0705;22660 R002.0733;22726 R002.0707;24708 R002.0734;25755 R002.0709;26506 R002.0735;26561 R002.0711;18210 R002.0771;22178 R002.0713;25632 R002.0759;25773 R002.0715;19052 R002.0738;22753 R002.0717;26026 R002.0739;26594 R002.0719;27417 R002.0760;27440 R002.0721;27545 R002.0741;27600 R002.0723;27507 R002.0742;27607 R002.0725;27687 R002.0743;27722 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (527231) 33554432, degreeTerms% "04968 1;04972 -1;16691 -1;17021 -1;18013 -1;18446 -1;21792 -1;21911 -1;21920 -1;22538 -1;18925 -1;19032 -1;22660 -1;22726 -1;25964 -1;25999 -1;26506 -1;26561 -1;24473 -1;24683 -1;25632 -1;25773 -1;25981 -1;26539 -1;26026 -1;26594 -1;27461 -1;27500 -1;27545 -1;27600 -1;27631 -1;27680 -1;27687 -1;27722 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04972 R002.0695;16691 R002.0744;17021 R002.0698;18013 R002.0729;18446 R002.0699;21792 R002.0745;21911 R002.0702;21920 R002.0731;22538 R002.0703;18925 R002.0746;19032 R002.0706;22660 R002.0733;22726 R002.0707;25964 R002.0747;25999 R002.0710;26506 R002.0735;26561 R002.0711;24473 R002.0748;24683 R002.0714;25632 R002.0759;25773 R002.0715;25981 R002.0749;26539 R002.0718;26026 R002.0739;26594 R002.0719;27461 R002.0764;27500 R002.0722;27545 R002.0741;27600 R002.0723;27631 R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-742165) 67108864, degreeTerms% "04968 1;04971 -1;16693 -1;18004 -1;17031 -1;18461 -1;21792 -1;21911 -1;21920 -1;22538 -1;24479 -1;25628 -1;24708 -1;25755 -1;25964 -1;25999 -1;26506 -1;26561 -1;18936 -1;22676 -1;19052 -1;22753 -1;25981 -1;26539 -1;26026 -1;26594 -1;27464 -1;27552 -1;27507 -1;27607 -1;27631 -1;27680 -1;27687 -1;27722 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04971 R002.0695;16693 R002.0752;18004 R002.0700;17031 R002.0730;18461 R002.0701;21792 R002.0745;21911 R002.0702;21920 R002.0731;22538 R002.0703;24479 R002.0753;25628 R002.0708;24708 R002.0734;25755 R002.0709;25964 R002.0747;25999 R002.0710;26506 R002.0735;26561 R002.0711;18936 R002.0754;22676 R002.0716;19052 R002.0738;22753 R002.0717;25981 R002.0749;26539 R002.0718;26026 R002.0739;26594 R002.0719;27464 R002.0772;27552 R002.0724;27507 R002.0742;27607 R002.0725;27631 R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-20133) 67108864, degreeTerms% "04968 1;04970 -1;17969 -1;18207 -1;22034 -1;22160 -1;18925 -1;19032 -1;22660 -1;22726 -1;24479 -1;25628 -1;24708 -1;25755 -1;25964 -1;25999 -1;26506 -1;26561 -1;27394 -1;27410 -1;27417 -1;27440 -1;27461 -1;27500 -1;27545 -1;27600 -1;27464 -1;27552 -1;27507 -1;27607 -1;27631 -1;27680 -1;27687 -1;27722 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04970 R002.0695;17969 R002.0756;18207 R002.0770;22034 R002.0732;22160 R002.0705;18925 R002.0746;19032 R002.0706;22660 R002.0733;22726 R002.0707;24479 R002.0753;25628 R002.0708;24708 R002.0734;25755 R002.0709;25964 R002.0747;25999 R002.0710;26506 R002.0735;26561 R002.0711;27394 R002.0773;27410 R002.0720;27417 R002.0760;27440 R002.0721;27461 R002.0764;27500 R002.0722;27545 R002.0741;27600 R002.0723;27464 R002.0772;27552 R002.0724;27507 R002.0742;27607 R002.0725;27631 R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1288643) 67108864, degreeTerms% "04968 1;04969 -1;17963 -1;22046 -1;18210 -1;22178 -1;24473 -1;24683 -1;25632 -1;25773 -1;18936 -1;22676 -1;19052 -1;22753 -1;25981 -1;26539 -1;26026 -1;26594 -1;27394 -1;27410 -1;27417 -1;27440 -1;27461 -1;27500 -1;27545 -1;27600 -1;27464 -1;27552 -1;27507 -1;27607 -1;27631 -1;27680 -1;27687 -1;27722 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04969 R002.0695;17963 R002.0762;22046 R002.0712;18210 R002.0771;22178 R002.0713;24473 R002.0748;24683 R002.0714;25632 R002.0759;25773 R002.0715;18936 R002.0754;22676 R002.0716;19052 R002.0738;22753 R002.0717;25981 R002.0749;26539 R002.0718;26026 R002.0739;26594 R002.0719;27394 R002.0773;27410 R002.0720;27417 R002.0760;27440 R002.0721;27461 R002.0764;27500 R002.0722;27545 R002.0741;27600 R002.0723;27464 R002.0772;27552 R002.0724;27507 R002.0742;27607 R002.0725;27631 R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2286359) 33554432, degreeTerms% "04975 1;04978 -1;16252 -1;16909 -1;17024 -1;18449 -2;18006 -1;21913 -1;22539 -1;18208 -1;22164 -2;19037 -1;22732 -2;25629 -1;25758 -2;26005 -1;26567 -2;22037 -1;24688 -1;22664 -1;26512 -1;27414 -1;27441 -1;27502 -1;27602 -2;27547 -1;27682 -1;27723 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04978 R002.0763;16252 R002.0696;16909 R002.0697;17024 R002.0698;18449 R002.0699;18006 R002.0700;18449 R002.0701;21913 R002.0702;22539 R002.0703;18208 R002.0704;22164 R002.0705;19037 R002.0706;22732 R002.0707;25629 R002.0708;25758 R002.0709;26005 R002.0710;26567 R002.0711;22037 R002.0712;22164 R002.0713;24688 R002.0714;25758 R002.0715;22664 R002.0716;22732 R002.0717;26512 R002.0718;26567 R002.0719;27414 R002.0720;27441 R002.0721;27502 R002.0722;27602 R002.0723;27547 R002.0724;27602 R002.0725;27682 R002.0726;27723 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2286359) 33554432, degreeTerms% "04975 1;04978 -1;16252 -1;16909 -1;18006 -1;18449 -2;17024 -1;21913 -1;22539 -1;22037 -1;22164 -2;22664 -1;22732 -2;24688 -1;25758 -2;26512 -1;26567 -2;18208 -1;25629 -1;19037 -1;26005 -1;27414 -1;27441 -1;27547 -1;27602 -2;27502 -1;27682 -1;27723 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04978 R002.0763;16252 R002.0696;16909 R002.0697;17024 R002.0698;18449 R002.0699;18006 R002.0700;18449 R002.0701;21913 R002.0702;22539 R002.0703;18208 R002.0704;22164 R002.0705;19037 R002.0706;22732 R002.0707;25629 R002.0708;25758 R002.0709;26005 R002.0710;26567 R002.0711;22037 R002.0712;22164 R002.0713;24688 R002.0714;25758 R002.0715;22664 R002.0716;22732 R002.0717;26512 R002.0718;26567 R002.0719;27414 R002.0720;27441 R002.0721;27502 R002.0722;27602 R002.0723;27547 R002.0724;27602 R002.0725;27682 R002.0726;27723 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1106391) 67108864, degreeTerms% "04975 1;04977 -1;16692 -1;17024 -1;18006 -1;18449 -1;21793 -1;21913 -2;22539 -1;18928 -1;19037 -1;22664 -1;22732 -1;25968 -2;26005 -2;26512 -2;26567 -2;24475 -1;24688 -1;25629 -1;25758 -1;27463 -1;27502 -1;27547 -1;27602 -1;27632 -1;27682 -2;27723 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04977 R002.0763;16692 R002.0744;17024 R002.0698;18006 R002.0729;18449 R002.0699;21793 R002.0745;21913 R002.0702;21913 R002.0731;22539 R002.0703;18928 R002.0746;19037 R002.0706;22664 R002.0733;22732 R002.0707;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;24475 R002.0748;24688 R002.0714;25629 R002.0759;25758 R002.0715;25968 R002.0749;26512 R002.0718;26005 R002.0739;26567 R002.0719;27463 R002.0764;27502 R002.0722;27547 R002.0741;27602 R002.0723;27632 R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1106391) 67108864, degreeTerms% "04975 1;04977 -1;16692 -1;18006 -1;17024 -1;18449 -1;21793 -1;21913 -2;22539 -1;24475 -1;25629 -1;24688 -1;25758 -1;25968 -2;26005 -2;26512 -2;26567 -2;18928 -1;22664 -1;19037 -1;22732 -1;27463 -1;27547 -1;27502 -1;27602 -1;27632 -1;27682 -2;27723 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04977 R002.0763;16692 R002.0744;17024 R002.0698;18006 R002.0729;18449 R002.0699;21793 R002.0745;21913 R002.0702;21913 R002.0731;22539 R002.0703;18928 R002.0746;19037 R002.0706;22664 R002.0733;22732 R002.0707;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;24475 R002.0748;24688 R002.0714;25629 R002.0759;25758 R002.0715;25968 R002.0749;26512 R002.0718;26005 R002.0739;26567 R002.0719;27463 R002.0764;27502 R002.0722;27547 R002.0741;27602 R002.0723;27632 R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-343307) 16777216, degreeTerms% "04975 1;04976 -1;17966 -1;18208 -1;22037 -1;22164 -1;18928 -1;19037 -1;22664 -1;22732 -1;24475 -1;25629 -1;24688 -1;25758 -1;25968 -1;26005 -1;26512 -1;26567 -1;27396 -1;27414 -2;27441 -1;27463 -2;27502 -2;27547 -2;27602 -2;27632 -1;27682 -2;27723 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04976 R002.0763;17966 R002.0774;18208 R002.0704;22037 R002.0732;22164 R002.0705;18928 R002.0746;19037 R002.0706;22664 R002.0733;22732 R002.0707;24475 R002.0753;25629 R002.0708;24688 R002.0734;25758 R002.0709;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;27396 R002.0775;27414 R002.0720;27414 R002.0740;27441 R002.0721;27463 R002.0764;27502 R002.0722;27547 R002.0741;27602 R002.0723;27463 R002.0755;27547 R002.0724;27502 R002.0742;27602 R002.0725;27632 R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-343307) 16777216, degreeTerms% "04975 1;04976 -1;17966 -1;22037 -1;18208 -1;22164 -1;24475 -1;24688 -1;25629 -1;25758 -1;18928 -1;22664 -1;19037 -1;22732 -1;25968 -1;26512 -1;26005 -1;26567 -1;27396 -1;27414 -2;27441 -1;27463 -2;27502 -2;27547 -2;27602 -2;27632 -1;27682 -2;27723 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04976 R002.0763;17966 R002.0774;18208 R002.0704;22037 R002.0732;22164 R002.0705;18928 R002.0746;19037 R002.0706;22664 R002.0733;22732 R002.0707;24475 R002.0753;25629 R002.0708;24688 R002.0734;25758 R002.0709;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;27396 R002.0775;27414 R002.0720;27414 R002.0740;27441 R002.0721;27463 R002.0764;27502 R002.0722;27547 R002.0741;27602 R002.0723;27463 R002.0755;27547 R002.0724;27502 R002.0742;27602 R002.0725;27632 R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6863863) 67108864, degreeTerms% "00251 1;00257 -1;00845 -1;01398 -1;01260 -1;02184 -1;01918 -1;02757 -1;02182 -1;03077 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00257 P001.0464;00845 P001.0465;01260 P001.0453;01918 P001.0461;02182 P001.0455;01398 P001.0466;02184 P001.0457;02757 P001.0463;03077 P001.0459"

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

end EN.Certificate.ReplayDegreeRows.Rows04624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-44796961) 67108864, degreeTerms% "00251 1;00252 -1;01067 -1;01398 -1;01923 -1;02184 -1;02546 -1;02757 -1;02752 -1;03077 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00252 P001.0464;01067 P001.0474;01923 P001.0456;01398 P001.0466;02184 P001.0457;02546 P001.0476;02752 P001.0458;02757 P001.0463;03077 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-18139481) 67108864, degreeTerms% "00251 1;00259 -1;00842 -1;01260 -1;01923 -1;02184 -1;01389 -1;02182 -1;02752 -1;03077 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00259 P001.0451;00842 P001.0452;01260 P001.0453;01389 P001.0454;02182 P001.0455;01923 P001.0456;02184 P001.0457;02752 P001.0458;03077 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6749019) 33554432, degreeTerms% "00251 1;00254 -1;01055 -1;01918 -1;02546 -1;02757 -1;01389 -1;02182 -1;02752 -1;03077 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00254 P001.0451;01055 P001.0475;01389 P001.0454;01918 P001.0461;02182 P001.0455;02546 P001.0476;02752 P001.0458;02757 P001.0463;03077 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1411207) 33554432, degreeTerms% "01053 1;01063 -1;03938 -1;05463 -1;04239 -1;06322 -1;05152 -1;08288 -1;05851 -1;08791 -1;05981 -1;09596 -1;06278 -1;09726 -1;08564 -1;10018 -1;08755 -1;10198 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01063 P001.0608;03938 P001.0625;04239 P001.0610;05152 P001.0626;05851 P001.0612;05981 P001.0627;06278 P001.0614;08564 P001.0628;08755 P001.0616;05463 P001.0629;06322 P001.0618;08288 P001.0630;08791 P001.0620;09596 P002.0642;09726 P001.0622;10018 P001.0632;10198 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6097367) 67108864, degreeTerms% "01053 1;01054 -1;04984 -1;05463 -1;06015 -1;06322 -1;07069 -1;08288 -1;08584 -1;08791 -1;09507 -1;09596 -1;09561 -1;09726 -1;09778 -1;10018 -1;10003 -1;10198 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01054 P001.0608;04984 P001.0639;06015 R002.0766;05463 P001.0629;06322 P001.0618;07069 P001.0635;08584 P001.0619;08288 P001.0630;08791 P001.0620;09507 R001.0451;09561 P001.0621;09596 P002.0642;09726 P001.0622;09778 P001.0636;10003 P001.0623;10018 P001.0632;10198 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-11384863) 67108864, degreeTerms% "01053 1;01068 -1;03917 -1;04239 -1;06015 -1;06322 -1;05095 -1;05851 -1;08584 -1;08791 -1;05429 -1;06278 -1;09561 -1;09726 -1;08268 -1;08755 -1;10003 -1;10198 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01068 P001.0608;03917 P004.1592;04239 P001.0610;05095 P001.0611;05851 P001.0612;05429 P001.0613;06278 P001.0614;08268 P001.0615;08755 P001.0616;06015 R002.0766;06322 P001.0618;08584 P001.0619;08791 P001.0620;09561 P001.0621;09726 P001.0622;10003 P001.0623;10198 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4367563) 67108864, degreeTerms% "01053 1;01059 -1;04722 -1;05152 -1;07069 -1;08288 -1;05095 -1;05851 -1;08584 -1;08791 -1;07027 -1;08564 -1;09778 -1;10018 -1;08268 -1;08755 -1;10003 -1;10198 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01059 P001.0608;04722 P001.0633;05095 P001.0611;05152 P001.0626;05851 P001.0612;07027 P001.0634;08268 P001.0615;08564 P001.0628;08755 P001.0616;07069 P001.0635;08584 P001.0619;08288 P001.0630;08791 P001.0620;09778 P001.0636;10003 P001.0623;10018 P001.0632;10198 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-86811) 1048576, degreeTerms% "01053 1;01056 -1;04951 -1;05981 -1;09507 -1;09596 -1;05429 -1;06278 -1;09561 -1;09726 -1;07027 -1;08564 -1;09778 -1;10018 -1;08268 -1;08755 -1;10003 -1;10198 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01056 P001.0608;04951 P001.0637;05429 P001.0613;05981 P001.0627;06278 P001.0614;07027 P001.0634;08268 P001.0615;08564 P001.0628;08755 P001.0616;09507 R001.0451;09561 P001.0621;09596 P002.0642;09726 P001.0622;09778 P001.0636;10003 P001.0623;10018 P001.0632;10198 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2553307) 67108864, degreeTerms% "04979 1;04985 -1;16253 -1;16910 -1;17023 -1;18451 -1;18007 -1;18463 -1;21914 -1;22542 -1;18209 -1;22162 -1;19035 -1;22729 -1;25631 -1;25761 -1;26004 -1;26568 -1;22044 -1;22173 -1;24687 -1;25776 -1;22673 -1;22747 -1;26540 -1;26595 -1;27413 -1;27442 -1;27503 -1;27603 -1;27553 -1;27608 -1;27683 -1;27724 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04985 R002.0695;16253 R002.0696;16910 R002.0697;17023 R002.0698;18451 R002.0699;18007 R002.0700;18463 R002.0701;21914 R002.0702;22542 R002.0703;18209 R002.0770;22162 R002.0705;19035 R002.0706;22729 R002.0707;25631 R002.0708;25761 R002.0709;26004 R002.0710;26568 R002.0711;22044 R002.0712;22173 R002.0713;24687 R002.0714;25776 R002.0715;22673 R002.0716;22747 R002.0717;26540 R002.0718;26595 R002.0719;27413 R002.0720;27442 R002.0721;27503 R002.0722;27603 R002.0723;27553 R002.0724;27608 R002.0725;27683 R002.0726;27724 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-20315) 4194304, degreeTerms% "04979 1;04984 -1;16258 -1;16910 -1;18014 -1;18451 -1;17030 -1;18463 -1;21921 -1;22542 -1;22036 -1;22162 -1;22662 -1;22729 -1;24706 -1;25761 -1;26513 -1;26568 -1;18213 -1;22173 -1;25635 -1;25776 -1;19049 -1;22747 -1;26025 -1;26595 -1;27418 -1;27442 -1;27548 -1;27603 -1;27508 -1;27608 -1;27688 -1;27724 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04984 R002.0695;16258 R002.0728;16910 R002.0697;18014 R002.0729;18451 R002.0699;17030 R002.0730;18463 R002.0701;21921 R002.0731;22542 R002.0703;22036 R002.0732;22162 R002.0705;22662 R002.0733;22729 R002.0707;24706 R002.0734;25761 R002.0709;26513 R002.0735;26568 R002.0711;18213 R002.0771;22173 R002.0713;25635 R002.0759;25776 R002.0715;19049 R002.0738;22747 R002.0717;26025 R002.0739;26595 R002.0719;27418 R002.0740;27442 R002.0721;27548 R002.0741;27603 R002.0723;27508 R002.0742;27608 R002.0725;27688 R002.0743;27724 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-252345) 33554432, degreeTerms% "04979 1;04983 -1;16682 -1;17023 -1;18014 -1;18451 -1;21794 -1;21914 -1;21921 -1;22542 -1;18927 -1;19035 -1;22662 -1;22729 -1;25967 -1;26004 -1;26513 -1;26568 -1;24469 -1;24687 -1;25635 -1;25776 -1;25980 -1;26540 -1;26025 -1;26595 -1;27457 -1;27503 -1;27548 -1;27603 -1;27633 -1;27683 -1;27688 -1;27724 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04983 R002.0695;16682 R002.0744;17023 R002.0698;18014 R002.0729;18451 R002.0699;21794 R002.0745;21914 R002.0702;21921 R002.0731;22542 R002.0703;18927 R002.0746;19035 R002.0706;22662 R002.0733;22729 R002.0707;25967 R002.0747;26004 R002.0710;26513 R002.0735;26568 R002.0711;24469 R002.0767;24687 R002.0714;25635 R002.0759;25776 R002.0715;25980 R002.0749;26540 R002.0718;26025 R002.0739;26595 R002.0719;27457 R002.0764;27503 R002.0722;27548 R002.0741;27603 R002.0723;27633 R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1241591) 33554432, degreeTerms% "04979 1;04982 -1;16683 -1;18007 -1;17030 -1;18463 -1;21794 -1;21914 -1;21921 -1;22542 -1;24472 -1;25631 -1;24706 -1;25761 -1;25967 -1;26004 -1;26513 -1;26568 -1;18935 -1;22673 -1;19049 -1;22747 -1;25980 -1;26540 -1;26025 -1;26595 -1;27459 -1;27553 -1;27508 -1;27608 -1;27633 -1;27683 -1;27688 -1;27724 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04982 R002.0695;16683 R002.0752;18007 R002.0700;17030 R002.0730;18463 R002.0701;21794 R002.0745;21914 R002.0702;21921 R002.0731;22542 R002.0703;24472 R002.0768;25631 R002.0708;24706 R002.0734;25761 R002.0709;25967 R002.0747;26004 R002.0710;26513 R002.0735;26568 R002.0711;18935 R002.0754;22673 R002.0716;19049 R002.0738;22747 R002.0717;25980 R002.0749;26540 R002.0718;26025 R002.0739;26595 R002.0719;27459 R002.0755;27553 R002.0724;27508 R002.0742;27608 R002.0725;27633 R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-593039) 33554432, degreeTerms% "04979 1;04981 -1;17972 -1;18209 -1;22036 -1;22162 -1;18927 -1;19035 -1;22662 -1;22729 -1;24472 -1;25631 -1;24706 -1;25761 -1;25967 -1;26004 -1;26513 -1;26568 -1;27397 -1;27413 -1;27418 -1;27442 -1;27457 -1;27503 -1;27548 -1;27603 -1;27459 -1;27553 -1;27508 -1;27608 -1;27633 -1;27683 -1;27688 -1;27724 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04981 R002.0695;17972 R002.0756;18209 R002.0770;22036 R002.0732;22162 R002.0705;18927 R002.0746;19035 R002.0706;22662 R002.0733;22729 R002.0707;24472 R002.0768;25631 R002.0708;24706 R002.0734;25761 R002.0709;25967 R002.0747;26004 R002.0710;26513 R002.0735;26568 R002.0711;27397 R002.0769;27413 R002.0720;27418 R002.0740;27442 R002.0721;27457 R002.0764;27503 R002.0722;27548 R002.0741;27603 R002.0723;27459 R002.0755;27553 R002.0724;27508 R002.0742;27608 R002.0725;27633 R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4136055) 67108864, degreeTerms% "04979 1;04980 -1;17967 -1;22044 -1;18213 -1;22173 -1;24469 -1;24687 -1;25635 -1;25776 -1;18935 -1;22673 -1;19049 -1;22747 -1;25980 -1;26540 -1;26025 -1;26595 -1;27397 -1;27413 -1;27418 -1;27442 -1;27457 -1;27503 -1;27548 -1;27603 -1;27459 -1;27553 -1;27508 -1;27608 -1;27633 -1;27683 -1;27688 -1;27724 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04980 R002.0695;17967 R002.0762;22044 R002.0712;18213 R002.0771;22173 R002.0713;24469 R002.0767;24687 R002.0714;25635 R002.0759;25776 R002.0715;18935 R002.0754;22673 R002.0716;19049 R002.0738;22747 R002.0717;25980 R002.0749;26540 R002.0718;26025 R002.0739;26595 R002.0719;27397 R002.0769;27413 R002.0720;27418 R002.0740;27442 R002.0721;27457 R002.0764;27503 R002.0722;27548 R002.0741;27603 R002.0723;27459 R002.0755;27553 R002.0724;27508 R002.0742;27608 R002.0725;27633 R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;00007 -1;00031 -1;00084 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00007 P001.0441;00031 P001.0442;00084 P001.0443"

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;00007 -1;00031 -1;00084 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-670729) 33554432, degreeTerms% "00018 1;00019 -1;00226 -1;00475 -1;00403 -1;00580 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00019 P001.0442;00226 P001.0450;00403 P001.0472;00475 P001.0446;00580 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1258231) 16777216, degreeTerms% "00018 1;00022 -1;00168 -1;00475 -1;00280 -1;00580 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00022 P001.0442;00168 P001.0444;00280 P001.0445;00475 P001.0446;00580 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, degreeTerms% "00018 1;00032 -1;00120 -1;00403 -1;00280 -1;00580 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00032 P001.0442;00120 P001.0471;00280 P001.0445;00403 P001.0472;00580 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (142559) 33554432, degreeTerms% "00165 1;00166 -1;01008 -1;02519 -1;01283 -1;02627 -2;01836 -1;02032 -1;03024 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00166 P001.0451;01008 P001.0460;01283 P001.0454;01836 P002.0640;02032 P001.0455;02519 P001.0462;02627 P001.0458;02627 P001.0463;03024 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (142559) 33554432, degreeTerms% "00165 1;00166 -1;01008 -1;02519 -1;01836 -1;02627 -2;01283 -1;02032 -1;03024 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00166 P001.0451;01008 P001.0460;01283 P001.0454;01836 P002.0640;02032 P001.0455;02519 P001.0462;02627 P001.0458;02627 P001.0463;03024 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (27295) 67108864, degreeTerms% "00165 1;00171 -1;00754 -1;01283 -1;01836 -1;02627 -1;01110 -1;02032 -2;03024 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00171 P001.0451;00754 P001.0484;01110 P001.0453;01283 P001.0454;02032 P001.0455;01836 P001.0607;02032 P001.0457;02627 P001.0458;03024 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (27295) 67108864, degreeTerms% "00165 1;00171 -1;00754 -1;01836 -1;01283 -1;02627 -1;01110 -1;02032 -2;03024 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00171 P001.0451;00754 P001.0484;01110 P001.0453;01283 P001.0454;02032 P001.0455;01836 P001.0607;02032 P001.0457;02627 P001.0458;03024 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-35305) 33554432, degreeTerms% "00216 1;00226 -1;00864 -1;01239 -1;01419 -1;02242 -1;01902 -1;02150 -1;02775 -1;03056 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00226 P001.0464;00864 P001.0465;01239 P001.0453;01902 P001.0461;02150 P001.0455;01419 P001.0466;02242 P001.0457;02775 P001.0517;03056 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-215893) 67108864, degreeTerms% "00216 1;00236 -1;00805 -1;01239 -1;01960 -1;02242 -1;01373 -1;02150 -1;02718 -1;03056 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00236 P001.0464;00805 P001.0452;01239 P001.0453;01373 P001.0454;02150 P001.0455;01960 P001.0456;02242 P001.0457;02718 P001.0458;03056 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4869337) 33554432, degreeTerms% "00216 1;00217 -1;01012 -1;01419 -1;01960 -1;02242 -1;02516 -1;02775 -1;02718 -1;03056 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00217 P001.0464;01012 P001.0474;01960 P001.0456;01419 P001.0466;02242 P001.0457;02516 P001.0467;02718 P001.0458;02775 P001.0517;03056 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2340943) 67108864, degreeTerms% "00216 1;00220 -1;01074 -1;01902 -1;01373 -1;02150 -1;02516 -1;02775 -1;02718 -1;03056 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00220 P001.0464;01074 P001.0460;01373 P001.0454;01902 P001.0461;02150 P001.0455;02516 P001.0467;02718 P001.0458;02775 P001.0517;03056 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1676575) 67108864, degreeTerms% "00998 1;00999 -1;04989 -1;05482 -1;07042 -1;08317 -1;06054 -1;06385 -1;08618 -1;08889 -1;09493 -1;09602 -1;09762 -1;10032 -1;09535 -1;09707 -1;09982 -1;10179 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00999 P001.0608;04989 P001.0639;06054 R002.0766;05482 P001.0629;06385 P001.0618;07042 P001.0635;08618 P001.0619;08317 P001.0630;08889 P001.0620;09493 P005.1611;09535 P001.0621;09602 P001.0631;09707 P001.0622;09762 P001.0636;09982 P001.0623;10032 P001.0632;10179 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-492237) 33554432, degreeTerms% "00998 1;01008 -1;03951 -1;05482 -1;05173 -1;08317 -1;04210 -1;06385 -1;05822 -1;08889 -1;05969 -1;09602 -1;08539 -1;10032 -1;06257 -1;09707 -1;08713 -1;10179 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01008 P001.0608;03951 P001.0625;04210 P001.0610;05173 P001.0626;05822 P001.0612;05969 P001.0627;06257 P001.0614;08539 P001.0628;08713 P001.0616;05482 P001.0629;06385 P001.0618;08317 P001.0630;08889 P001.0620;09602 P001.0631;09707 P001.0622;10032 P001.0632;10179 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (181819) 8388608, degreeTerms% "00998 1;01004 -1;04696 -1;07042 -1;05173 -1;08317 -1;05067 -1;08618 -1;05822 -1;08889 -1;07013 -1;09762 -1;08539 -1;10032 -1;08228 -1;09982 -1;08713 -1;10179 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01004 P001.0608;04696 P001.0633;05067 P001.0611;05173 P001.0626;05822 P001.0612;07013 P001.0634;08228 P001.0615;08539 P001.0628;08713 P001.0616;07042 P001.0635;08618 P001.0619;08317 P001.0630;08889 P001.0620;09762 P001.0636;09982 P001.0623;10032 P001.0632;10179 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-656297) 8388608, degreeTerms% "00998 1;01013 -1;03898 -1;06054 -1;04210 -1;06385 -1;05067 -1;08618 -1;05822 -1;08889 -1;05410 -1;09535 -1;06257 -1;09707 -1;08228 -1;09982 -1;08713 -1;10179 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01013 P001.0608;03898 P004.1592;04210 P001.0610;05067 P001.0611;05822 P001.0612;05410 P001.0613;06257 P001.0614;08228 P001.0615;08713 P001.0616;06054 R002.0766;06385 P001.0618;08618 P001.0619;08889 P001.0620;09535 P001.0621;09707 P001.0622;09982 P001.0623;10179 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-367445) 33554432, degreeTerms% "00998 1;01001 -1;04937 -1;09493 -1;05969 -1;09602 -1;07013 -1;09762 -1;08539 -1;10032 -1;05410 -1;09535 -1;06257 -1;09707 -1;08228 -1;09982 -1;08713 -1;10179 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01001 P001.0608;04937 P001.0637;05410 P001.0613;05969 P001.0627;06257 P001.0614;07013 P001.0634;08228 P001.0615;08539 P001.0628;08713 P001.0616;09493 P005.1611;09535 P001.0621;09602 P001.0631;09707 P001.0622;09762 P001.0636;09982 P001.0623;10032 P001.0632;10179 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04656
end
